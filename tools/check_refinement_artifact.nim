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

import std/[json, os, sets, strutils, tables]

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
  if schema notin ["eponym.refinement/v1", "eponym.refinement/v1.1"]:
    errors.add("schema must be eponym.refinement/v1 or eponym.refinement/v1.1")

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

  let nodes = root.getOrDefault("nodes")
  if nodes.isNil or nodes.kind != JArray or nodes.len == 0:
    return fail(errors & @["missing or empty nodes array"])

  var byId = initTable[string, JsonNode]()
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
  if roots.len != 1:
    errors.add("expected exactly one spec root, found " & $roots.len)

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
    if kind == "step" and schema == "eponym.refinement/v1.1":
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
