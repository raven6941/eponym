## Validate a refinement artifact (docs/refinement-artifact.md, issue #584).
##
## Usage: nim c -r tools/check_refinement_artifact.nim <artifact.json>
##
## v1 checks are structural plus reference checks: the schema version,
## unique node ids, a single spec root, parent links that resolve and
## reach the root, from/to chaining, the checked-status rule (a checked
## node may only depend on checked nodes), and that every cited .ep
## file/proc exists in the repo. It does NOT re-elaborate the cited
## procs — that is the checker's job via the CI matrix, which must
## check every cited file. A replay command that re-checks each cited
## proc in dependency order is a follow-up (see the design doc).

import std/[json, os, sequtils, sets, strutils, tables]

proc fail(errors: seq[string]): int =
  for e in errors: echo "FAIL: ", e
  return 1

proc procExists(file, name: string): bool =
  ## v1 heuristic: the .ep file declares `proc <name>` (followed by a
  ## space, paren, or newline). Good enough for reference checking;
  ## elaboration is the real check.
  let src = readFile(file)
  for line in src.splitLines():
    let t = line.strip()
    if t.startsWith("proc " & name & " ") or t.startsWith("proc " & name & "(") or
        t == "proc " & name:
      return true
  return false

proc main(): int =
  if paramCount() != 1:
    echo "usage: check_refinement_artifact <artifact.json>"
    return 2
  let path = paramStr(1)
  var errors: seq[string] = @[]
  var root: JsonNode
  try:
    root = parseJson(readFile(path))
  except CatchableError as e:
    return fail(@["cannot parse " & path & ": " & e.msg])

  let schema = root.getOrDefault("schema").getStr()
  if schema notin ["eponym.refinement/v1", "eponym.refinement/v1.1",
      "eponym.refinement/v1.2"]:
    errors.add("schema must be eponym.refinement/v1, v1.1, or v1.2")

  let spec = root.getOrDefault("spec")
  if spec.isNil or spec.kind != JObject:
    errors.add("missing spec object")
  else:
    let specFile = spec.getOrDefault("file").getStr()
    let specProc = spec.getOrDefault("proc").getStr()
    if specFile.len == 0 or not fileExists(specFile):
      errors.add("spec.file missing or not found: " & specFile)
    elif specProc.len > 0 and not procExists(specFile, specProc):
      errors.add("spec.proc " & specProc & " not declared in " & specFile)
    if schema == "eponym.refinement/v1.2":
      let telescope = spec.getOrDefault("telescope")
      if telescope.kind != JArray:
        errors.add("v1.2 spec needs a telescope array")
      else:
        var rootNames = initHashSet[string]()
        for binder in telescope:
          if binder.kind != JObject or binder.getOrDefault("name").getStr().len == 0 or
              binder.getOrDefault("type").getStr().len == 0:
            errors.add("v1.2 spec telescope binders need name and type strings")
          else:
            let name = binder["name"].getStr()
            if name in rootNames: errors.add("v1.2 spec telescope binder is not fresh: " & name)
            rootNames.incl(name)
      if spec.getOrDefault("type").getStr().len == 0:
        errors.add("v1.2 spec needs a type")

  let nodes = root.getOrDefault("nodes")
  if nodes.isNil or nodes.kind != JArray or nodes.len == 0:
    return fail(errors & @["missing or empty nodes array"])

  var byId = initTable[string, JsonNode]()
  var telescopeById = initTable[string, seq[JsonNode]]()
  var roots: seq[string] = @[]
  for n in nodes:
    let id = n.getOrDefault("id").getStr()
    if id.len == 0:
      errors.add("node without id")
      continue
    if id in byId:
      errors.add("duplicate node id: " & id)
    byId[id] = n
    if n.getOrDefault("kind").getStr() == "spec":
      roots.add(id)
      if schema == "eponym.refinement/v1.2":
        let telescope = spec.getOrDefault("telescope")
        if telescope.kind == JArray:
          telescopeById[id] = telescope.getElems()
    elif schema == "eponym.refinement/v1.2" and
        n.getOrDefault("kind").getStr() == "step":
      let telescope = n.getOrDefault("telescope")
      if telescope.kind == JArray:
        telescopeById[id] = telescope.getElems()
  if roots.len != 1:
    errors.add("expected exactly one spec root, found " & $roots.len)
  elif schema == "eponym.refinement/v1.2" and not spec.isNil and spec.kind == JObject:
    let rootNode = byId[roots[0]]
    if rootNode.getOrDefault("term").getStr() != spec.getOrDefault("term").getStr() or
        rootNode.getOrDefault("file").getStr() != spec.getOrDefault("file").getStr():
      errors.add("v1.2 spec node must match the top-level spec file and term")

  # Resolve parents, check chaining and the checked-status rule.
  var checkedCount = 0
  var speculative: seq[string] = @[]
  for n in nodes:
    let id = n.getOrDefault("id").getStr()
    let kind = n.getOrDefault("kind").getStr()
    let status = n.getOrDefault("status").getStr()
    if status notin ["checked", "speculative"]:
      errors.add("node " & id & ": status must be checked|speculative, got " & status)
    if status == "checked": inc checkedCount
    else: speculative.add(id)
    if kind == "spec":
      if n.hasKey("parent"):
        errors.add("spec node " & id & " must not have a parent")
      continue
    if kind != "step":
      errors.add("node " & id & ": unknown kind " & kind)
      continue
    let parentId = n.getOrDefault("parent").getStr()
    if parentId.len == 0 or parentId notin byId:
      errors.add("node " & id & ": parent does not resolve: " & parentId)
      continue
    let parent = byId[parentId]
    let parentTelescope = telescopeById.getOrDefault(parentId)
    var currentTelescope: seq[JsonNode] = @[]
    if schema == "eponym.refinement/v1.2":
      let telescope = n.getOrDefault("telescope")
      if telescope.kind != JArray:
        errors.add("node " & id & ": v1.2 step needs a telescope array")
      else:
        currentTelescope = telescope.getElems()
        telescopeById[id] = currentTelescope
      let stepKind = n.getOrDefault("stepKind").getStr()
      if stepKind notin ["rewrite", "generalize"]:
        errors.add("node " & id & ": v1.2 stepKind must be rewrite|generalize")
      if n.getOrDefault("toType").getStr().len == 0:
        errors.add("node " & id & ": v1.2 step needs toType")
      if stepKind == "rewrite":
        if currentTelescope.len != parentTelescope.len:
          errors.add("node " & id & ": rewrite step must preserve its parent telescope")
        else:
          for i in 0 ..< currentTelescope.len:
            if currentTelescope[i] != parentTelescope[i]:
              errors.add("node " & id & ": rewrite telescope must equal its parent telescope")
        if n.hasKey("instance"):
          errors.add("node " & id & ": rewrite step must not have an instance")
      elif stepKind == "generalize":
        if currentTelescope.len <= parentTelescope.len:
          errors.add("node " & id & ": generalize step must add trailing binders")
        else:
          var seen = initHashSet[string]()
          for binder in parentTelescope:
            let name = binder.getOrDefault("name").getStr()
            if name.len > 0: seen.incl(name)
          var fresh = true
          for i in 0 ..< parentTelescope.len:
            if currentTelescope[i] != parentTelescope[i]:
              errors.add("node " & id & ": generalize telescope must preserve its parent as a prefix")
              fresh = false
              break
          for i in parentTelescope.len ..< currentTelescope.len:
            let binder = currentTelescope[i]
            if binder.kind != JObject or binder.getOrDefault("name").getStr().len == 0 or
                binder.getOrDefault("type").getStr().len == 0:
              errors.add("node " & id & ": introduced telescope binders need name and type strings")
              fresh = false
              continue
            let name = binder["name"].getStr()
            if name in seen:
              errors.add("node " & id & ": generalize binder is not fresh: " & name)
              fresh = false
            seen.incl(name)
          let instance = n.getOrDefault("instance")
          if instance.kind != JObject:
            errors.add("node " & id & ": generalize step needs an instance object")
          elif fresh:
            let introducedCount = currentTelescope.len - parentTelescope.len
            if instance.len != introducedCount:
              errors.add("node " & id & ": instance must map every introduced binder exactly once")
            for i in parentTelescope.len ..< currentTelescope.len:
              let name = currentTelescope[i].getOrDefault("name").getStr()
              if name notin instance or instance[name].kind != JString or
                  instance[name].getStr().len == 0:
                errors.add("node " & id & ": instance is missing term for binder " & name)
            for name, value in instance:
              if name notin seen or name in parentTelescope.mapIt(it.getOrDefault("name").getStr()):
                errors.add("node " & id & ": instance maps a non-introduced binder " & name)
              if value.kind != JString or value.getStr().len == 0:
                errors.add("node " & id & ": instance value for " & name & " must be a term string")
      if schema == "eponym.refinement/v1.2":
        let parentType = if parent.getOrDefault("kind").getStr() == "spec":
          spec.getOrDefault("type").getStr()
        else:
          parent.getOrDefault("toType").getStr()
        if n.getOrDefault("toType").getStr() != parentType:
          errors.add("node " & id & ": step value type must match its parent")
    let parentTo =
      if parent.getOrDefault("kind").getStr() == "spec":
        parent.getOrDefault("term").getStr()
      else:
        parent.getOrDefault("to").getStr()
    if n.getOrDefault("from").getStr() != parentTo:
      errors.add("node " & id & ": from does not match parent to (" &
        n.getOrDefault("from").getStr() & " vs " & parentTo & ")")
    if n.getOrDefault("to").getStr().len == 0:
      errors.add("node " & id & ": empty to term")
    if kind == "step" and schema in ["eponym.refinement/v1.1", "eponym.refinement/v1.2"]:
      let telescope = n.getOrDefault("telescope")
      if telescope.isNil or telescope.kind != JArray:
        errors.add("node " & id & ": v1.1 step needs a telescope array")
      else:
        for binder in telescope:
          if binder.kind != JObject or binder.getOrDefault("name").getStr().len == 0 or
              binder.getOrDefault("type").getStr().len == 0:
            errors.add("node " & id & ": telescope binders need name and type strings")
      if n.getOrDefault("toType").getStr().len == 0:
        errors.add("node " & id & ": v1.1 step needs toType")
    # Walk ancestors: a checked node needs all ancestors checked.
    if status == "checked":
      var cur = parentId
      var seen = initHashSet[string]()
      while cur.len > 0 and cur in byId and cur notin seen:
        seen.incl(cur)
        let anc = byId[cur]
        if anc.getOrDefault("status").getStr() != "checked":
          errors.add("node " & id & ": checked but ancestor " & cur & " is not checked")
          break
        cur = anc.getOrDefault("parent").getStr()
    # Justification references.
    let j = n.getOrDefault("justification")
    if j.isNil or j.kind != JObject:
      errors.add("node " & id & ": missing justification")
      continue
    let jkind = j.getOrDefault("kind").getStr()
    if schema == "eponym.refinement/v1.2" and jkind == "trans":
      errors.add("node " & id & ": trans is not supported as a v1.2 step justification")
    if j.hasKey("args"):
      if j["args"].kind != JArray:
        errors.add("node " & id & ": justification args must be an array")
      else:
        for arg in j["args"]:
          if arg.kind != JString:
            errors.add("node " & id & ": justification args must be term strings")
    if j.hasKey("direction") and j["direction"].getStr() notin ["fwd", "sym"]:
      errors.add("node " & id & ": justification direction must be fwd or sym")
    case jkind
    of "refl", "cong":
      discard
    of "trans":
      for s in j.getOrDefault("steps"):
        if s.getStr() notin byId:
          errors.add("node " & id & ": trans step does not resolve: " & s.getStr())
    of "lemma", "induction":
      let jf = j.getOrDefault("file").getStr()
      let jp = j.getOrDefault("proc").getStr()
      if jf.len == 0 or not fileExists(jf):
        errors.add("node " & id & ": justification file not found: " & jf)
      elif jp.len > 0 and not procExists(jf, jp):
        errors.add("node " & id & ": justification proc " & jp &
          " not declared in " & jf)
      if jkind == "induction" and j.getOrDefault("eliminator").getStr().len == 0:
        errors.add("node " & id & ": induction justification needs an eliminator")
    of "shed":
      if j.getOrDefault("goalId").getStr().len == 0:
        errors.add("node " & id & ": shed justification needs a goalId")
      if status == "checked":
        errors.add("node " & id & ": shed justification cannot be checked")
    else:
      errors.add("node " & id & ": unknown justification kind " & jkind)

  let proj = root.getOrDefault("projection")
  if proj.isNil or proj.kind != JObject:
    errors.add("missing projection object")
  else:
    let pf = proj.getOrDefault("file").getStr()
    if pf.len == 0 or not fileExists(pf):
      errors.add("projection.file missing or not found: " & pf)
    else:
      for field in ["term", "proof"]:
        let p = proj.getOrDefault(field).getStr()
        if p.len == 0:
          errors.add("projection." & field & " missing")
        elif not procExists(pf, p):
          errors.add("projection." & field & " " & p & " not declared in " & pf)

  if errors.len > 0:
    return fail(errors)
  echo "OK: " & path & " (" & $nodes.len & " nodes, " & $checkedCount &
    " checked, " & $speculative.len & " speculative" &
    (if speculative.len > 0: ": " & speculative.join(", ") else: "") & ")"
  return 0

quit(main())
