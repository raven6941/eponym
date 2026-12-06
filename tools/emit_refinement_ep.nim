## Emit a checked .ep projection from an eponym.refinement/v1.1 artifact.
##
## Usage: nim c -r tools/emit_refinement_ep.nim <artifact.json> <out.ep>

import std/[algorithm, json, os, sequtils, sets, strutils, tables]

proc die(message: string) {.noreturn.} =
  raise newException(ValueError, message)

proc required(n: JsonNode, key, where: string): JsonNode =
  if not n.hasKey(key): die(where & ": missing " & key)
  n[key]

proc stringField(n: JsonNode, key, where: string): string =
  let v = required(n, key, where)
  if v.kind != JString or v.getStr().len == 0: die(where & ": " & key & " must be a non-empty string")
  v.getStr()

proc argsOf(j: JsonNode, where: string): seq[string] =
  if not j.hasKey("args"): return @[]
  if j["args"].kind != JArray: die(where & ": args must be an array")
  for a in j["args"]:
    if a.kind != JString: die(where & ": args must contain strings")
    result.add(a.getStr())

proc directionOf(j: JsonNode, where: string): string =
  result = j.getOrDefault("direction").getStr("fwd")
  if result notin ["fwd", "sym"]: die(where & ": direction must be fwd or sym")

proc app(name: string, args: seq[string]): string =
  if args.len == 0: return name
  var rendered: seq[string] = @[]
  for arg in args:
    if arg.contains({' ', '\t', '\n'}): rendered.add("(" & arg & ")")
    else: rendered.add(arg)
  name & " " & rendered.join(" ")

proc calcEndpoint(term: string): string =
  if term.contains({' ', '\t', '\n'}): "(" & term & ")" else: term

proc parens(term: string): string = "(" & term & ")"

proc binderNames(telescope: JsonNode): seq[string] =
  for binder in telescope:
    result.add(stringField(binder, "name", "telescope binder"))

proc binderText(telescope: JsonNode): string =
  var binders: seq[string] = @[]
  for binder in telescope:
    binders.add(stringField(binder, "name", "telescope binder") & " : " &
      stringField(binder, "type", "telescope binder"))
  if binders.len == 0: "" else: " " & binders.mapIt("(" & it & ")").join(" ")

proc proofExpression(node: JsonNode, toType, fromTerm, toTerm: string): string =
  let id = node["id"].getStr()
  let j = node["justification"]
  let jk = j["kind"].getStr()
  let args = argsOf(j, "step " & id & " justification")
  let direction = directionOf(j, "step " & id & " justification")
  var proof: string
  case jk
  of "refl":
    proof = "refl (" & toType & ") " & parens(toTerm)
  of "lemma", "cong", "induction":
    var procName: string
    if jk == "cong":
      if j.hasKey("ref"):
        procName = stringField(j, "ref", "step " & id & " justification")
      elif j.hasKey("proc"):
        procName = stringField(j, "proc", "step " & id & " justification")
      else:
        die("step " & id & ": cong justification needs ref or proc")
    else:
      procName = stringField(j, "proc", "step " & id & " justification")
    proof = app(procName, args)
  of "trans":
    die("step " & id & ": trans inside a v1.2 step is not supported yet")
  else:
    die("step " & id & ": unsupported justification " & jk)
  if direction == "sym":
    proof = "sym (" & toType & ") " & parens(toTerm) & " " &
      parens(fromTerm) & " " & parens(proof)
  proof

proc emitRefinementV12(root: JsonNode, artifactPath, outPath: string): string =
  let spec = required(root, "spec", "artifact")
  let nodes = required(root, "nodes", "artifact")
  if nodes.kind != JArray or nodes.len < 2:
    die("v1.2 artifact needs a spec node and at least one step")
  let rootTel = required(spec, "telescope", "v1.2 spec")
  if rootTel.kind != JArray: die("v1.2 spec telescope must be an array")
  let specFile = stringField(spec, "file", "artifact spec")
  let rootType = stringField(spec, "type", "v1.2 spec")
  let rootTerm = stringField(spec, "term", "v1.2 spec")
  let specId = stringField(nodes[0], "id", "v1.2 spec node")
  if nodes[0].getOrDefault("kind").getStr() != "spec" or
      nodes[0].getOrDefault("id").getStr() != specId:
    die("v1.2 nodes must start with the spec root")
  if nodes[0].getOrDefault("term").getStr() != rootTerm or
      nodes[0].getOrDefault("file").getStr() != specFile:
    die("v1.2 spec node must match the top-level spec file and term")
  var rootNames = initHashSet[string]()
  for binder in rootTel:
    let name = stringField(binder, "name", "spec telescope")
    if name in rootNames: die("v1.2 spec telescope binder is not fresh: " & name)
    rootNames.incl(name)

  var byId = initTable[string, JsonNode]()
  var imports = initHashSet[string]()
  imports.incl(specFile)
  let projection = root.getOrDefault("projection")
  if not projection.isNil and projection.kind == JObject and
      projection.getOrDefault("file").getStr().len > 0:
    imports.incl(projection["file"].getStr())
  var steps: seq[JsonNode] = @[]
  var emitted = initHashSet[string]()
  for index in 0 ..< nodes.len:
    let node = nodes[index]
    let id = stringField(node, "id", "node")
    if id in byId: die("duplicate node id: " & id)
    byId[id] = node
    if index == 0: continue
    if node.getOrDefault("kind").getStr() != "step":
      die("v1.2 supports only linear step nodes after the spec root")
    let parent = stringField(node, "parent", "step " & id)
    let expectedParent = if index == 1: specId else: steps[^1]["id"].getStr()
    if parent != expectedParent: die("step " & id & ": v1.2 steps must form a linear ordered chain")
    let safe = id.replace('-', '_')
    for suffix in ["_term", "_eq"]:
      let name = safe & suffix
      if name in emitted: die("step " & id & ": emitted name collision: " & name)
      emitted.incl(name)
    let stepKind = node.getOrDefault("stepKind").getStr()
    if stepKind notin ["rewrite", "generalize"]:
      die("step " & id & ": stepKind must be rewrite or generalize")
    let justification = required(node, "justification", "step " & id)
    if justification.kind != JObject: die("step " & id & ": justification must be an object")
    let jk = stringField(justification, "kind", "step " & id & " justification")
    if jk notin ["refl", "lemma", "cong", "induction"]:
      die("step " & id & ": v1.2 emittable justifications are refl, lemma, cong, induction")
    if justification.hasKey("file"):
      imports.incl(stringField(justification, "file", "step " & id & " justification"))
    if stepKind == "generalize":
      let parentTel = if index == 1: rootTel else: steps[^1]["telescope"]
      let tel = required(node, "telescope", "step " & id)
      if tel.kind != JArray or tel.len <= parentTel.len:
        die("step " & id & ": generalize must add trailing telescope binders")
      for i in 0 ..< parentTel.len:
        if tel[i] != parentTel[i]:
          die("step " & id & ": generalize telescope must preserve its parent prefix")
      var seenBinders = initHashSet[string]()
      for binder in parentTel:
        seenBinders.incl(stringField(binder, "name", "step " & id & " parent telescope"))
      for i in parentTel.len ..< tel.len:
        let name = stringField(tel[i], "name", "step " & id & " telescope")
        if name in seenBinders:
          die("step " & id & ": generalize binder is not fresh: " & name)
        seenBinders.incl(name)
      let instance = required(node, "instance", "generalize step " & id)
      if instance.kind != JObject or instance.len != tel.len - parentTel.len:
        die("step " & id & ": instance must map every introduced binder exactly once")
      for i in parentTel.len ..< tel.len:
        let name = stringField(tel[i], "name", "step " & id & " telescope")
        if not instance.hasKey(name): die("step " & id & ": instance missing binder " & name)
        let instanceName = safe & "_instance_" & name.replace('-', '_')
        if instanceName in emitted: die("step " & id & ": emitted name collision: " & instanceName)
        emitted.incl(instanceName)
      for name in instance.keys:
        if name notin seenBinders or name in binderNames(parentTel):
          die("step " & id & ": instance maps a non-introduced binder: " & name)
    steps.add(node)

  if steps.len > 4:
    die("v1.2 chain currently supports at most four steps")
  var output: seq[string] = @[
    "# Generated by tools/emit_refinement_ep.nim; do not edit.",
    "# Source artifact: " & relativePath(artifactPath, getCurrentDir())
  ]
  let outDir = parentDir(outPath)
  for source in imports.toSeq().sorted():
    output.add("import \"" & relativePath(absolutePath(source), outDir).replace('\\', '/') & "\"")
  output.add("")

  # Emit each transition's term and equality. A generalize step's equality
  # has the parent telescope and its right side is the generalized term at
  # the recorded instance; it never claims equality at a free binder.
  for index, node in steps:
    let id = node["id"].getStr()
    let safe = id.replace('-', '_')
    let tel = node["telescope"]
    let toType = stringField(node, "toType", "step " & id)
    let toTerm = stringField(node, "to", "step " & id)
    output.add("proc " & safe & "_term" & binderText(tel) & " : " & toType & " =")
    output.add("  " & toTerm)
    output.add("")
    let stepKind = node["stepKind"].getStr()
    let proofTel = if stepKind == "generalize":
      (if index == 0: rootTel else: steps[index - 1]["telescope"])
    else:
      tel
    var proofToTerm = toTerm
    if stepKind == "generalize":
      let instance = node["instance"]
      var termArgs = binderNames(proofTel)
      for i in proofTel.len ..< tel.len:
        let name = tel[i]["name"].getStr()
        termArgs.add(stringField(instance, name, "step " & id & " instance"))
        let instanceProc = safe & "_instance_" & name.replace('-', '_')
        let binderType = stringField(tel[i], "type", "step " & id & " telescope")
        output.add("proc " & instanceProc & binderText(proofTel) & " : " & binderType & " =")
        output.add("  " & instance[name].getStr())
        output.add("")
      proofToTerm = app(safe & "_term", termArgs)
    let fromTerm = stringField(node, "from", "step " & id)
    let eqType = "Eq (" & toType & ") " & parens(fromTerm) & " " & parens(proofToTerm)
    output.add("proc " & safe & "_eq" & binderText(proofTel) & " : " & eqType & " =")
    output.add("  " & proofExpression(node, toType, fromTerm, proofToTerm))
    output.add("")

  # Build a fully specialized chain under the spec telescope. Each
  # generalization records a term-level instance; later proof steps receive
  # the accumulated instance arguments before transitivity is checked.
  var env = initTable[string, string]()
  for binder in rootTel:
    let name = stringField(binder, "name", "spec telescope")
    env[name] = name
  var previousChain = ""
  var previousTo = rootTerm
  for index, node in steps:
    let id = node["id"].getStr()
    let safe = id.replace('-', '_')
    let stepKind = node["stepKind"].getStr()
    var priorEnv = initTable[string, string]()
    for name, value in env:
      priorEnv[name] = value
    let parentTel = if index == 0: rootTel else: steps[index - 1]["telescope"]
    if stepKind == "generalize":
      let tel = node["telescope"]
      for i in parentTel.len ..< tel.len:
        let binderName = tel[i]["name"].getStr()
        var args: seq[string] = @[]
        for parentBinder in parentTel:
          args.add(priorEnv[parentBinder["name"].getStr()])
        let instanceProc = safe & "_instance_" & binderName.replace('-', '_')
        env[binderName] = app(instanceProc, args)
    let proofTel = if stepKind == "generalize": parentTel else: node["telescope"]
    var proofArgs: seq[string] = @[]
    for binder in proofTel:
      proofArgs.add((if stepKind == "generalize": priorEnv else: env)[binder["name"].getStr()])
    let proofCall = app(safe & "_eq", proofArgs)
    var termArgs: seq[string] = @[]
    for binder in node["telescope"]:
      termArgs.add(env[binder["name"].getStr()])
    let currentTo = app(safe & "_term", termArgs)
    let chainName = if index == steps.high:
      "__eponym_artifact_chain"
    else:
      "__eponym_artifact_chain_" & $index
    let chainType = "Eq (" & rootType & ") " & parens(rootTerm) & " " & parens(currentTo)
    output.add("proc " & chainName & binderText(rootTel) & " : " & chainType & " =")
    if index == 0:
      output.add("  " & proofCall)
    else:
      let previousProof = app(previousChain, binderNames(rootTel))
      output.add("  calc2 (" & rootType & ") " & calcEndpoint(rootTerm) & " " &
        calcEndpoint(previousTo) & " " & calcEndpoint(currentTo) & " " &
        parens(previousProof) & " " & parens(proofCall))
    output.add("")
    previousChain = chainName
    previousTo = currentTo
  output.add("proc __eponym_artifact_final_term" & binderText(rootTel) &
    " : " & rootType & " =")
  output.add("  " & previousTo)
  output.add("")
  result = output.join("\n") & "\n"
  writeFile(outPath, result)

proc emitRefinementEp*(artifactArg, outArg: string): string =
  let artifactPath = absolutePath(artifactArg)
  let outPath = absolutePath(outArg)
  var root: JsonNode
  try:
    root = parseJson(readFile(artifactPath))
  except CatchableError as e:
    die("cannot parse " & artifactPath & ": " & e.msg)
  let schema = root.getOrDefault("schema").getStr()
  if schema == "eponym.refinement/v1.2":
    return emitRefinementV12(root, artifactPath, outPath)
  if schema != "eponym.refinement/v1.1":
    die("artifact must use schema eponym.refinement/v1.1 or v1.2")

  let nodes = required(root, "nodes", "artifact")
  if nodes.kind != JArray: die("artifact: nodes must be an array")
  var byId = initTable[string, JsonNode]()
  var emitted = initHashSet[string]()
  var steps: seq[JsonNode] = @[]
  var imports = initHashSet[string]()
  for field in ["spec", "projection"]:
    let source = root.getOrDefault(field).getOrDefault("file").getStr()
    if source.len > 0: imports.incl(source)
  for node in nodes:
    let kind = stringField(node, "kind", "node")
    let id = stringField(node, "id", "node")
    if id in byId: die("step " & id & ": duplicate node id")
    byId[id] = node
    if kind != "step": continue
    let safe = id.replace("-", "_")
    for suffix in ["_term", "_eq"]:
      let name = safe & suffix
      if name in emitted: die("step " & id & ": emitted name collision: " & name)
      emitted.incl(name)
    let justification = required(node, "justification", "step " & id)
    if justification.kind != JObject: die("step " & id & ": justification must be an object")
    let jk = stringField(justification, "kind", "step " & id & " justification")
    if jk == "shed": die("step " & id & ": shed justifications are not emittable")
    if jk notin ["refl", "lemma", "cong", "trans", "induction"]:
      die("step " & id & ": justification kind is not emittable: " & jk)
    if jk == "trans": imports.incl("lib/calc.ep")
    for field in ["file"]:
      if justification.hasKey(field): imports.incl(justification[field].getStr())
    if node.hasKey("file"): imports.incl(node["file"].getStr())
    steps.add(node)

  var output: seq[string] = @[
    "# Generated by tools/emit_refinement_ep.nim; do not edit.",
    "# Source artifact: " & relativePath(artifactPath, getCurrentDir())
  ]
  let outDir = parentDir(outPath)
  for source in imports.toSeq().sorted():
    if source.len == 0: continue
    output.add("import \"" & relativePath(absolutePath(source), outDir).replace('\\', '/') & "\"")
  if imports.len > 0: output.add("")

  for node in steps:
    let id = node["id"].getStr()
    let safe = id.replace("-", "_")
    let telescope = required(node, "telescope", "step " & id)
    let toType = stringField(node, "toType", "step " & id)
    var binders: seq[string] = @[]
    for binder in telescope:
      if binder.kind != JObject: die("step " & id & ": telescope binder must be an object")
      binders.add(stringField(binder, "name", "step " & id & " telescope") & " : " &
        stringField(binder, "type", "step " & id & " telescope"))
    let binderText = if binders.len == 0: "" else: " " & binders.mapIt("(" & it & ")").join(" ")
    let toTerm = stringField(node, "to", "step " & id)
    output.add("proc " & safe & "_term" & binderText & " : " & toType & " =")
    output.add("  " & toTerm)
    output.add("")

    let fromTerm = stringField(node, "from", "step " & id)
    let j = node["justification"]
    let jk = j["kind"].getStr()
    let args = argsOf(j, "step " & id & " justification")
    let direction = directionOf(j, "step " & id & " justification")
    var proof: string
    case jk
    of "refl":
      proof = "refl (" & toType & ") (" & toTerm & ")"
    of "lemma", "cong", "induction":
      var procName: string
      if jk == "cong":
        if j.hasKey("ref"):
          procName = stringField(j, "ref", "step " & id & " justification")
        elif j.hasKey("proc"):
          procName = stringField(j, "proc", "step " & id & " justification")
        else:
          die("step " & id & ": cong justification needs ref or proc")
      else:
        procName = stringField(j, "proc", "step " & id & " justification")
      proof = app(procName, args)
      if direction == "sym": proof = "sym (" & toType & ") (" & toTerm & ") (" & fromTerm & ") (" & proof & ")"
    of "trans":
      let listed = required(j, "steps", "step " & id & " justification")
      if listed.kind != JArray or listed.len < 2 or listed.len > 4:
        die("step " & id & ": trans needs 2 to 4 cited steps")
      var proofNames: seq[string] = @[]
      var endpoints: seq[string] = @[fromTerm]
      let scope = telescope.mapIt(it["name"].getStr())
      for index in 0 ..< listed.len:
        let cited = listed[index]
        let citedId = cited.getStr()
        if citedId notin byId: die("step " & id & ": trans step does not resolve: " & citedId)
        let citedNode = byId[citedId]
        if citedNode.getOrDefault("kind").getStr() != "step":
          die("step " & id & ": trans citation is not a step: " & citedId)
        var citedArgs: seq[string] = @[]
        for binder in citedNode["telescope"]:
          let name = stringField(binder, "name", "step " & citedId & " telescope")
          if name notin scope:
            die("step " & id & ": trans cited step " & citedId &
              " binder " & name & " is not in scope")
          citedArgs.add(name)
        let proofApp = citedId.replace("-", "_") & "_eq" &
          (if citedArgs.len > 0: " " & citedArgs.join(" ") else: "")
        proofNames.add(if proofApp.contains(' '): "(" & proofApp & ")" else: proofApp)
        if index < listed.len - 1:
          endpoints.add(stringField(citedNode, "to", "step " & citedId))
      endpoints.add(toTerm)
      let calc = "calc" & $listed.len
      proof = calc & " (" & toType & ") " & endpoints.mapIt(calcEndpoint(it)).join(" ") &
        " " & proofNames.join(" ")
      if direction == "sym": proof = "sym (" & toType & ") (" & toTerm & ") (" & fromTerm & ") (" & proof & ")"
    output.add("proc " & safe & "_eq" & binderText & " : Eq (" & toType & ") (" & fromTerm & ") (" & toTerm & ") =")
    output.add("  " & proof)
    output.add("")

  try:
    result = output.join("\n") & "\n"
    writeFile(outPath, result)
  except CatchableError as e:
    die("cannot write " & outPath & ": " & e.msg)

proc main(): int =
  if paramCount() != 2:
    stderr.writeLine("usage: emit_refinement_ep <artifact.json> <out.ep>")
    return 2
  try:
    discard emitRefinementEp(paramStr(1), paramStr(2))
    let root = parseJson(readFile(paramStr(1)))
    var count = 0
    for node in root.getOrDefault("nodes"):
      if node.getOrDefault("kind").getStr() == "step": inc count
    echo "OK: emitted " & absolutePath(paramStr(2)) & " (" & $count & " steps)"
    return 0
  except CatchableError as e:
    stderr.writeLine("emit_refinement_ep: " & e.msg)
    return 1

when isMainModule:
  quit(main())
