## Shared validation for the public agent refinement bundle (#811).
##
## Schema `eponym.agent-refinement-bundle/v1` is the producer-to-consumer
## handoff: the exact Nim document, proof/spec source, refinement artifact,
## trust policy, the full `.ep` source closure, and the producer's
## checked-state receipt, each file as a relative materialization `path`
## plus its exact `source` text. Both the producer exporter
## (`tools/export_agent_bundle.nim`) and the consumer acceptance tool
## (`tools/accept_agent_bundle.nim`) validate through this module so the
## two sides cannot drift on what a well-formed bundle is. Validation here
## is structural only: it establishes neither proof validity nor caller
## authorization, which the consumer establishes against a policy digest
## pinned outside the bundle.

import std/[json, os, sets, strutils, unicode]
import sha256

const BundleSchema* = "eponym.agent-refinement-bundle/v1"

type
  BundleFile* = object
    path*: string
    source*: string
  Bundle* = object
    document*: BundleFile
    proofSource*: BundleFile
    artifact*: BundleFile
    policy*: BundleFile
    sources*: seq[BundleFile]
    receipt*: JsonNode

# Duplicate keys are rejected before parsing: Nim's JSON parser silently
# keeps the last value, which would let a producer smuggle a second policy
# or source past a reader that sees the first.
type DupScanner = object
  bytes: string
  pos: int

proc skipWs(s: var DupScanner) =
  while s.pos < s.bytes.len and s.bytes[s.pos] in {' ', '\t', '\n', '\r'}:
    inc s.pos

proc scanString(s: var DupScanner): string =
  if s.pos >= s.bytes.len or s.bytes[s.pos] != '"':
    raise newException(ValueError, "malformed bundle JSON: expected string")
  inc s.pos
  while s.pos < s.bytes.len:
    let c = s.bytes[s.pos]
    if c == '"':
      inc s.pos
      return
    if c == '\\':
      if s.pos + 1 >= s.bytes.len:
        raise newException(ValueError, "malformed bundle JSON: bad escape")
      let esc = s.bytes[s.pos + 1]
      if esc == 'u':
        if s.pos + 5 >= s.bytes.len:
          raise newException(ValueError, "malformed bundle JSON: bad \\u escape")
        let code = parseHexInt(s.bytes[s.pos + 2 .. s.pos + 5])
        result.add(Rune(code).toUTF8)
        s.pos += 6
      else:
        result.add(case esc
          of '"': "\""
          of '\\': "\\"
          of '/': "/"
          of 'b': "\b"
          of 'f': "\f"
          of 'n': "\n"
          of 'r': "\r"
          of 't': "\t"
          else: raise newException(ValueError,
            "malformed bundle JSON: bad escape"))
        s.pos += 2
    else:
      result.add(c)
      inc s.pos
  raise newException(ValueError, "malformed bundle JSON: unterminated string")

proc scanValue(s: var DupScanner)

proc scanObject(s: var DupScanner) =
  inc s.pos # '{'
  var seen = initHashSet[string]()
  s.skipWs()
  if s.pos < s.bytes.len and s.bytes[s.pos] == '}':
    inc s.pos
    return
  while true:
    s.skipWs()
    let key = s.scanString()
    if key in seen:
      raise newException(ValueError, "duplicate key in bundle: " & key)
    seen.incl(key)
    s.skipWs()
    if s.pos >= s.bytes.len or s.bytes[s.pos] != ':':
      raise newException(ValueError, "malformed bundle JSON: expected ':'")
    inc s.pos
    s.scanValue()
    s.skipWs()
    if s.pos < s.bytes.len and s.bytes[s.pos] == ',':
      inc s.pos
    elif s.pos < s.bytes.len and s.bytes[s.pos] == '}':
      inc s.pos
      return
    else:
      raise newException(ValueError, "malformed bundle JSON: expected ',' or '}'")

proc scanArray(s: var DupScanner) =
  inc s.pos # '['
  s.skipWs()
  if s.pos < s.bytes.len and s.bytes[s.pos] == ']':
    inc s.pos
    return
  while true:
    s.scanValue()
    s.skipWs()
    if s.pos < s.bytes.len and s.bytes[s.pos] == ',':
      inc s.pos
    elif s.pos < s.bytes.len and s.bytes[s.pos] == ']':
      inc s.pos
      return
    else:
      raise newException(ValueError, "malformed bundle JSON: expected ',' or ']'")

proc scanValue(s: var DupScanner) =
  s.skipWs()
  if s.pos >= s.bytes.len:
    raise newException(ValueError, "malformed bundle JSON: unexpected end")
  case s.bytes[s.pos]
  of '{': s.scanObject()
  of '[': s.scanArray()
  of '"': discard s.scanString()
  else:
    while s.pos < s.bytes.len and
        s.bytes[s.pos] notin {' ', '\t', '\n', '\r', ',', '}', ']'}:
      inc s.pos

proc rejectDuplicateKeys*(bytes: string) =
  var s = DupScanner(bytes: bytes)
  s.scanValue()
  s.skipWs()
  if s.pos != s.bytes.len:
    raise newException(ValueError, "malformed bundle JSON: trailing content")

proc exactFields*(node: JsonNode, where: string, fields: openArray[string]) =
  if node.kind != JObject:
    raise newException(ValueError, where & " must be a JSON object")
  for key in node.keys:
    if key notin fields:
      raise newException(ValueError, "unknown field in " & where & ": " & key)
  for field in fields:
    if field notin node:
      raise newException(ValueError, "missing field in " & where & ": " & field)

proc checkedPath*(path, where, suffix: string): string =
  ## Bundle paths are materialization paths inside the consumer root:
  ## relative, forward-slash, no traversal, no hidden producer state.
  if path.len == 0 or path.isAbsolute or '\\' in path or
      path.startsWith("./") or path.endsWith("/"):
    raise newException(ValueError, "invalid bundle path for " & where & ": " & path)
  for part in path.split('/'):
    if part.len == 0 or part == "." or part == ".." or part == ".git":
      raise newException(ValueError,
        "invalid bundle path for " & where & ": " & path)
  if not path.endsWith(suffix):
    raise newException(ValueError,
      "bundle path for " & where & " must end in " & suffix & ": " & path)
  path

proc bundleFile*(node: JsonNode, where, suffix: string): BundleFile =
  exactFields(node, where, ["path", "source"])
  if node["path"].kind != JString or node["source"].kind != JString:
    raise newException(ValueError, where & " path and source must be strings")
  result.path = checkedPath(node["path"].getStr(), where, suffix)
  result.source = node["source"].getStr()
  if result.source.len == 0:
    raise newException(ValueError, where & " source must not be empty")

proc checkReceipt*(receipt: JsonNode, documentSource: string)

proc parseBundle*(bytes: string): Bundle =
  rejectDuplicateKeys(bytes)
  let root = parseJson(bytes)
  exactFields(root, "bundle", ["schema", "document", "proofSource",
    "artifact", "policy", "sources", "producerReceipt"])
  if root["schema"].kind != JString or root["schema"].getStr() != BundleSchema:
    raise newException(ValueError, "unsupported bundle schema")
  result.document = bundleFile(root["document"], "document", ".nim")
  result.proofSource = bundleFile(root["proofSource"], "proofSource", ".ep")
  result.artifact = bundleFile(root["artifact"], "artifact", ".json")
  result.policy = bundleFile(root["policy"], "policy", ".json")
  if root["sources"].kind != JArray:
    raise newException(ValueError, "bundle sources must be an array")
  for i, entry in root["sources"].elems:
    result.sources.add(bundleFile(entry, "sources[" & $i & "]", ".ep"))
  var paths = initHashSet[string]()
  for f in @[result.document, result.proofSource, result.artifact,
      result.policy] & result.sources:
    if f.path in paths:
      raise newException(ValueError, "duplicate bundle path: " & f.path)
    paths.incl(f.path)
  checkReceipt(root["producerReceipt"], result.document.source)
  result.receipt = root["producerReceipt"]

proc checkReceipt*(receipt: JsonNode, documentSource: string) =
  ## The receipt is producer evidence only. It must at least be the versioned
  ## checked-state receipt for this exact document; neither export nor
  ## acceptance relies on it for proof validity or caller authorization.
  exactFields(receipt, "producerReceipt", ["schema", "stateId",
    "sourceDigests", "assurance", "strictArtifactVerified"])
  if receipt["schema"].getStr() != "eponym.checked-state-receipt/v1" or
      receipt["assurance"].getStr() != "server-checked-state-only" or
      receipt["strictArtifactVerified"].kind != JBool or
      receipt["strictArtifactVerified"].getBool():
    raise newException(ValueError, "unsupported producer receipt")
  if receipt["sourceDigests"].kind != JArray:
    raise newException(ValueError, "producer receipt sourceDigests must be an array")
  var documentDigest = ""
  for entry in receipt["sourceDigests"]:
    if entry.kind == JObject and entry.getOrDefault("role").getStr() == "document":
      documentDigest = entry.getOrDefault("sha256").getStr()
  if documentDigest != sha256Hex(documentSource):
    raise newException(ValueError,
      "bundle document does not match producer receipt digest")

proc relativeBundlePath(fromDir, toPath: string): string =
  ## `toPath` spelled relative to directory `fromDir` (both bundle
  ## materialization paths, forward-slash), the way an embedded
  ## `import "...ep"` in a document in `fromDir` names it.
  let fromParts = if fromDir.len == 0: @[] else: fromDir.split('/')
  let toParts = toPath.split('/')
  var common = 0
  while common < fromParts.len and common < toParts.len - 1 and
      fromParts[common] == toParts[common]:
    inc common
  var parts: seq[string] = @[]
  for _ in common ..< fromParts.len:
    parts.add("..")
  parts.add(toParts[common .. ^1])
  parts.join("/")

proc resolveBundleImport(docDir, spelling: string): string =
  ## Normalize an `import "..."` spelling against the document's bundle
  ## directory. Returns "" when the spelling escapes the bundle root.
  var parts: seq[string] = @[]
  let joined = if docDir.len == 0: spelling else: docDir & "/" & spelling
  for part in joined.split('/'):
    if part.len == 0 or part == ".":
      continue
    elif part == "..":
      if parts.len == 0: return ""
      discard parts.pop()
    else:
      parts.add(part)
  parts.join("/")

proc skipBlockComment(source: string, start: int): int =
  ## Position just past the block comment starting at `start` (`#[` or
  ## the documentation form `##[`), honoring nesting of either form.
  ## An unterminated comment runs to the end: such a document does not
  ## compile anyway, and failing closed only rejects it earlier. The
  ## `##[` form matters because treating it as a line comment blanks
  ## only its first line, leaving the remaining comment text to be
  ## scanned as code. The closers are not interchangeable: Nim closes a
  ## documentation block comment only at `]##`, so a `]#` inside `##[`
  ## leaves the comment open (verified against the compiler) and the
  ## text after it must not be scanned as code. `]##` also closes a
  ## plain `#[`; popping one level for it can over-blank mixed nesting
  ## Nim would have closed sooner, which only fails closed.
  var stack = @[source.continuesWith("##[", start)]
  result = start + (if stack[0]: 3 else: 2)
  while result < source.len and stack.len > 0:
    if source.continuesWith("##[", result):
      stack.add(true)
      result += 3
    elif source.continuesWith("#[", result):
      stack.add(false)
      result += 2
    elif source.continuesWith("]##", result):
      discard stack.pop()
      result += 3
    elif source.continuesWith("]#", result) and not stack[^1]:
      discard stack.pop()
      result += 2
    else:
      inc result

proc isBlockCommentStart(source: string, pos: int): bool =
  source.continuesWith("#[", pos) or source.continuesWith("##[", pos)

proc documentImportSpellings(source: string): seq[string] =
  ## Every string literal in import position in a Nim document: after the
  ## word `import` (any whitespace, including line breaks, between the
  ## keyword and the literal) and each comma-separated literal following
  ## it. Nim-level imports of modules (`import eponym_mac`) name no string
  ## and contribute nothing.
  var scanPos = 0
  while true:
    let at = source.find("import", scanPos)
    if at < 0: break
    scanPos = at + len("import")
    let beforeOk = at == 0 or source[at - 1] notin IdentChars
    let afterOk = scanPos >= source.len or source[scanPos] notin IdentChars
    if not (beforeOk and afterOk):
      continue
    var pos = scanPos
    proc skipWsAndComments() =
      # Nim allows comments wherever whitespace goes, including between
      # the keyword, the literal, and the separating comma.
      while pos < source.len:
        if source[pos] in {' ', '\t', '\r', '\n'}:
          inc pos
        elif source[pos] == '#':
          if isBlockCommentStart(source, pos):
            pos = skipBlockComment(source, pos)
          else:
            while pos < source.len and source[pos] != '\n':
              inc pos
        else:
          break
    while true:
      skipWsAndComments()
      if pos >= source.len or source[pos] != '"':
        break
      inc pos
      var spelling = ""
      while pos < source.len and source[pos] != '"':
        if source[pos] == '\\' and pos + 1 < source.len:
          # Decode escapes the way Nim does: the macro reads the decoded
          # strVal, so `import "lib/extra\x2eep"` names lib/extra.ep
          # while an undecoded scan sees no `.ep` suffix at all.
          let esc = source[pos + 1]
          case esc
          of 'x':
            if pos + 3 < source.len and
                source[pos + 2] in HexDigits and
                source[pos + 3] in HexDigits:
              spelling.add(char(parseHexInt(source[pos + 2 .. pos + 3])))
              pos += 4
            else:
              spelling.add(esc)
              pos += 2
          of 'u':
            if pos + 2 < source.len and source[pos + 2] == '{':
              let close = source.find('}', pos + 3)
              if close > pos + 3 and close - pos <= 10:
                try:
                  spelling.add(Rune(parseHexInt(
                    source[pos + 3 ..< close])).toUTF8)
                  pos = close + 1
                except ValueError:
                  spelling.add(esc)
                  pos += 2
              else:
                spelling.add(esc)
                pos += 2
            elif pos + 5 < source.len and
                source[pos + 2 .. pos + 5].allCharsInSet(HexDigits):
              spelling.add(Rune(parseHexInt(
                source[pos + 2 .. pos + 5])).toUTF8)
              pos += 6
            else:
              spelling.add(esc)
              pos += 2
          of 'n': spelling.add('\n'); pos += 2
          of 'r': spelling.add('\r'); pos += 2
          of 't': spelling.add('\t'); pos += 2
          else:
            spelling.add(esc)
            pos += 2
        else:
          spelling.add(source[pos])
          inc pos
      if pos >= source.len:
        break # unterminated literal: the document does not compile anyway
      inc pos # closing quote
      result.add(spelling)
      skipWsAndComments()
      if pos < source.len and source[pos] == ',':
        inc pos
      else:
        break
    scanPos = max(scanPos, pos)

proc documentCode(source: string): string =
  ## The document with comments and string/char literals blanked out, so
  ## a positive identifier requirement cannot be satisfied by a mention
  ## in a comment or string. Stripped comments become a single space to
  ## preserve identifier boundaries; stripped literals become `""` so
  ## a literal in import position stays visible as an import item
  ## instead of looking like a section-style import whose entries are
  ## the following indented lines. Unterminated literals strip to the
  ## end: such a document does not compile anyway, and failing closed
  ## here only rejects it earlier.
  var pos = 0
  while pos < source.len:
    let c = source[pos]
    if c == '#' and isBlockCommentStart(source, pos):
      pos = skipBlockComment(source, pos)
      result.add(' ')
    elif c == '#':
      while pos < source.len and source[pos] != '\n':
        inc pos
      result.add(' ')
    elif c == '"' and source.continuesWith("\"\"\"", pos):
      let close = source.find("\"\"\"", pos + 3)
      pos = if close < 0: source.len else: close + 3
      result.add("\"\"")
    elif c == 'r' and pos + 1 < source.len and source[pos + 1] == '"' and
        (pos == 0 or source[pos - 1] notin IdentChars):
      if source.continuesWith("\"\"\"", pos + 1):
        # Raw long string: no escapes, ends at the next triple quote.
        # Stopping at the first quote of the opening triple would leave
        # the string body to be scanned as code.
        let close = source.find("\"\"\"", pos + 4)
        pos = if close < 0: source.len else: close + 3
      else:
        # Raw string: no escapes, ends at the next quote.
        let close = source.find('"', pos + 2)
        pos = if close < 0: source.len else: close + 1
      result.add("\"\"")
    elif c == '"':
      inc pos
      while pos < source.len and source[pos] != '"':
        if source[pos] == '\\': inc pos
        inc pos
      if pos < source.len: inc pos
      result.add("\"\"")
    elif c == '\'' and (pos == 0 or
        source[pos - 1] notin IdentChars + Digits):
      # Char literal ('x', '\n'); an apostrophe after an identifier or
      # number is a type suffix (1'i32), not a literal start.
      var endPos = pos + 1
      if endPos < source.len and source[endPos] == '\\':
        endPos += 2
        while endPos < source.len and source[endPos] in HexDigits:
          inc endPos
      elif endPos < source.len:
        inc endPos
      if endPos < source.len and source[endPos] == '\'':
        pos = endPos + 1
        result.add("\"\"")
      else:
        result.add(c)
        inc pos
    else:
      result.add(c)
      inc pos

proc referencesIdentifier(code, name: string): bool =
  ## Whether `code` (comments/strings already blanked) contains a bare
  ## reference to `name`. A member or qualified mention
  ## (`box.name`, `module.name`), an object/tuple field name
  ## (`Box(name: 1)`, a field declaration at line start), and a named
  ## argument (`f(name = 1)`) all spell the name without referencing
  ## the binding it names in scope, so none of them counts: a document
  ## whose only mention is one of those never touches the accepted
  ## implementation. A range endpoint (`1 .. name`) is a bare
  ## reference, as is a condition (`when name:`).
  var depth = 0
  var pos = 0
  while pos < code.len:
    let c = code[pos]
    if c in {'(', '[', '{'}:
      inc depth
      inc pos
    elif c in {')', ']', '}'}:
      if depth > 0: dec depth
      inc pos
    elif c in IdentStartChars or c == '`':
      let start = pos
      var ident = ""
      if c == '`':
        inc pos
        while pos < code.len and code[pos] != '`':
          ident.add(code[pos])
          inc pos
        if pos < code.len: inc pos
      else:
        while pos < code.len and code[pos] in IdentChars:
          ident.add(code[pos])
          inc pos
      if ident != name:
        continue
      var prev = start - 1
      while prev >= 0 and code[prev] in {' ', '\t', '\r', '\n'}:
        dec prev
      if prev >= 0 and code[prev] == '.' and
          not (prev > 0 and code[prev - 1] == '.'):
        continue # member/qualified mention, not the in-scope binding
      if prev >= 0 and code[prev] in IdentChars:
        var prevStart = prev
        while prevStart > 0 and code[prevStart - 1] in IdentChars:
          dec prevStart
        if code[prevStart .. prev] in ["block", "break"]:
          continue # a label, not a reference
      var next = pos
      while next < code.len and code[next] in {' ', '\t', '\r'}:
        inc next
      if next < code.len and code[next] == ':':
        var lineStart = start
        while lineStart > 0 and code[lineStart - 1] in {' ', '\t'}:
          dec lineStart
        if depth > 0 or lineStart == 0 or code[lineStart - 1] == '\n':
          continue # field name in a construction or declaration
      if next < code.len and code[next] == '=' and depth > 0 and
          not (next + 1 < code.len and code[next + 1] == '='):
        continue # named argument, not a reference
      return true
    else:
      inc pos
  false

proc normalizeIdent(name: string): string =
  ## Nim identifiers are style-insensitive apart from the first letter:
  ## underscores are ignored and later letters compare case-insensitively,
  ## so `map_then_length` and `mapThenLength` are the same identifier.
  for i, c in name:
    if c == '_': continue
    result.add(if i == 0: c else: c.toLowerAscii)

proc bindsIdentifier(code, name: string): bool =
  ## Whether `code` (comments/strings already blanked) binds `name` in a
  ## declaration: `proc`/`func`/`template`/`macro`/`iterator`/
  ## `converter`/`method`/`let`/`var`/`const`/`type`/`for`, including
  ## comma-separated and tuple-destructured name lists and backtick
  ## quoting, and in a parameter list: a routine's parameters (named,
  ## anonymous, or in the embedded block), its generic parameters, and
  ## a `lam(...)` binder, in an `as` binder (`except E as name` and
  ## an import alias `import std/strutils as name` both bind `name`
  ## in the document), on an entry line of a section-style
  ## `let`/`var`/`const`/`type` declaration, and as an `enum`
  ## member, and by an import: a module whose name is the target
  ## (`import name`, `import sub/name`, a bracket-list or
  ## section-style entry), a symbol brought in by
  ## `from module import name`, and the module name bound by
  ## `from name import nil`. Renaming on import (`import name as
  ## other`, `from module import name as other`) binds only the
  ## alias. Textual and fail-closed like the other
  ## document scans: a binding in a dead branch or a nested scope
  ## counts too.
  const bindingKeywords = ["proc", "func", "template", "macro",
    "iterator", "converter", "method", "let", "var", "const", "type",
    "for"]
  const routineKeywords = ["proc", "func", "template", "macro",
    "iterator", "converter", "method"]
  let target = normalizeIdent(name)
  proc skipWs(pos: var int) =
    while pos < code.len and code[pos] in {' ', '\t', '\r', '\n'}:
      inc pos
  proc parseIdent(pos: var int): string =
    skipWs(pos)
    if pos < code.len and code[pos] == '`':
      inc pos
      while pos < code.len and code[pos] != '`':
        result.add(code[pos])
        inc pos
      if pos < code.len: inc pos
    elif pos < code.len and code[pos] in IdentStartChars:
      while pos < code.len and code[pos] in IdentChars:
        result.add(code[pos])
        inc pos
  proc paramListBinds(start: int; closer: char;
      requireColon = false): bool =
    ## Whether the bracketed list opening at `start` binds the target
    ## in name position: an identifier at bracket depth zero before
    ## its group's `:`/`=`, where groups are separated by top-level
    ## `;` or by a top-level `,` after a type/default (a `,` before
    ## any `:` continues a shared-type name list: `a, b: int`).
    ## Identifiers inside nested brackets — a callback type, a
    ## `Sig(...)` index, a default value — are not name position.
    ## `requireColon` (for `lam`) keeps a plain call `lam(entry)`
    ## from reading as a binder list.
    var at = start + 1
    var depth = 0
    var expectingNames = true
    var sawColon = false
    var found = false
    while at < code.len:
      let c = code[at]
      if depth == 0 and c == closer:
        break
      elif c in {'(', '[', '{'}:
        inc depth
        inc at
      elif c in {')', ']', '}'}:
        if depth > 0: dec depth
        inc at
      elif depth == 0 and c in {':', '='}:
        if c == ':': sawColon = true
        expectingNames = false
        inc at
      elif depth == 0 and c in {';', ','}:
        expectingNames = true
        inc at
      elif c in IdentStartChars or c == '`':
        let bound = parseIdent(at)
        if depth == 0 and expectingNames and bound.len > 0 and
            normalizeIdent(bound) == target:
          found = true
      else:
        inc at
    found and (sawColon or not requireColon)
  proc lineStartOf(pos: int): int =
    result = pos
    while result > 0 and code[result - 1] != '\n':
      dec result
  proc indentOf(linePos: int): int =
    while linePos + result < code.len and
        code[linePos + result] in {' ', '\t'}:
      inc result
  proc skipInline(pos: var int; limit: int) =
    while pos < limit and code[pos] in {' ', '\t', '\r'}:
      inc pos
  proc entryBinds(contentPos, lineEnd: int): bool =
    ## Whether a section entry line binds the target: a tuple
    ## destructure, or a comma-separated name list (each name
    ## optionally exported, generic, or pragma-annotated) followed
    ## by `:`/`=` or the end of the line. A name followed by anything
    ## else is an expression, not an entry.
    var at = contentPos
    skipInline(at, lineEnd)
    if at < lineEnd and code[at] == '(':
      inc at
      while at < lineEnd and code[at] != ')':
        if code[at] in IdentStartChars or code[at] == '`':
          let bound = parseIdent(at)
          if bound.len > 0 and normalizeIdent(bound) == target:
            return true
        else:
          inc at
      return false
    var found = false
    while at < lineEnd:
      let bound = parseIdent(at)
      if bound.len == 0 or at > lineEnd:
        return false
      if normalizeIdent(bound) == target:
        found = true
      skipInline(at, lineEnd)
      if at < lineEnd and code[at] == '*':
        inc at
        skipInline(at, lineEnd)
      if at < lineEnd and code[at] == '[':
        if paramListBinds(at, ']'):
          found = true
        var depth = 0
        while at < lineEnd:
          if code[at] == '[': inc depth
          elif code[at] == ']':
            dec depth
            if depth == 0:
              inc at
              break
          inc at
        skipInline(at, lineEnd)
      if at + 1 < lineEnd and code[at] == '{' and code[at + 1] == '.':
        while at + 1 < lineEnd and
            not (code[at] == '.' and code[at + 1] == '}'):
          inc at
        at += 2
        skipInline(at, lineEnd)
      if at < lineEnd and code[at] == ',':
        inc at
        skipInline(at, lineEnd)
      elif at >= lineEnd or code[at] in {':', '='}:
        return found
      else:
        return false
    found
  proc sectionBinds(keywordPos, afterKeyword: int): bool =
    ## Whether a section-style declaration (`let`/`var`/`const`/
    ## `type` alone on its line) binds the target on one of its
    ## indented entry lines. Entries sit at the first entry's
    ## indent; deeper lines are entry bodies or continuations (an
    ## object type's fields, a wrapped value) and do not bind here.
    ## A `when`/`elif`/`else` entry opens a nested entry level.
    var at = afterKeyword
    while at < code.len and code[at] in {' ', '\t', '\r'}:
      inc at
    if at < code.len and code[at] != '\n':
      return false
    let keywordIndent = indentOf(lineStartOf(keywordPos))
    var stack: seq[int] = @[]
    var pendingConditional = false
    var linePos = at + 1
    while linePos < code.len:
      var lineEnd = linePos
      while lineEnd < code.len and code[lineEnd] != '\n':
        inc lineEnd
      let ind = indentOf(linePos)
      let contentPos = linePos + ind
      if contentPos < lineEnd:
        if stack.len == 0:
          if ind <= keywordIndent:
            return false
          stack.add(ind)
        while stack.len > 1 and ind < stack[^1]:
          discard stack.pop()
        if ind < stack[0]:
          return false
        if ind == stack[^1] or
            (ind > stack[^1] and pendingConditional):
          if ind > stack[^1]:
            stack.add(ind)
          var wordPos = contentPos
          let word = parseIdent(wordPos)
          if word in ["when", "elif", "else"]:
            pendingConditional = true
          else:
            pendingConditional = false
            if entryBinds(contentPos, lineEnd):
              return true
        else:
          pendingConditional = false
      linePos = lineEnd + 1
    false
  proc statementEnd(keywordPos, afterKeyword: int): int =
    ## End (exclusive) of an `import`/`from` statement starting at
    ## `keywordPos`: the first line, extended while it ends with a
    ## comma or an open bracket, and — for a section-style statement
    ## (`import` alone on its line, or `from module import` with the
    ## symbol list on following lines) — over the following lines
    ## indented past the keyword.
    let keywordIndent = indentOf(lineStartOf(keywordPos))
    var lineEnd = afterKeyword
    while lineEnd < code.len and code[lineEnd] != '\n':
      inc lineEnd
    var restBlank = true
    for i in afterKeyword ..< lineEnd:
      if code[i] notin {' ', '\t', '\r'}:
        restBlank = false
    var tail = lineEnd
    while tail > afterKeyword and code[tail - 1] in {' ', '\t', '\r'}:
      dec tail
    var tailStart = tail
    while tailStart > afterKeyword and
        code[tailStart - 1] in IdentChars:
      dec tailStart
    let section = restBlank or
      code[tailStart ..< tail] == "import"
    result = lineEnd
    while result < code.len:
      var depth = 0
      for i in afterKeyword ..< result:
        if code[i] == '[': inc depth
        elif code[i] == ']' and depth > 0: dec depth
      var last = result
      while last > afterKeyword and
          code[last - 1] in {' ', '\t', '\r', '\n'}:
        dec last
      let continues = depth > 0 or
        (last > afterKeyword and code[last - 1] == ',')
      var nextPos = result + 1
      while nextPos < code.len:
        var nextEnd = nextPos
        while nextEnd < code.len and code[nextEnd] != '\n':
          inc nextEnd
        if nextPos + indentOf(nextPos) < nextEnd:
          if continues or
              (section and indentOf(nextPos) > keywordIndent):
            result = nextEnd
            break
          return result
        nextPos = nextEnd + 1
      if nextPos >= code.len:
        return result
  proc splitItems(start, limit: int): seq[(int, int)] =
    ## Comma-separated items in `code[start ..< limit]`, splitting
    ## only at bracket depth zero.
    var depth = 0
    var itemStart = start
    var at = start
    while at < limit:
      let c = code[at]
      if c in {'(', '[', '{'}:
        inc depth
      elif c in {')', ']', '}'}:
        if depth > 0: dec depth
      elif c == ',' and depth == 0:
        result.add((itemStart, at))
        itemStart = at + 1
      inc at
    result.add((itemStart, limit))
  proc identsIn(start, limit: int): seq[string] =
    var at = start
    while at < limit:
      if code[at] in IdentStartChars or code[at] == '`':
        let word = parseIdent(at)
        if word.len > 0:
          result.add(word)
        elif at < limit:
          inc at
      else:
        inc at
  proc importItemBinds(start, limit: int): bool =
    ## Whether one import item binds the target: its last path
    ## component, unless renamed with `as` (the alias binds instead,
    ## caught by the `as` scan) or truncated by `except` (the module
    ## still binds; the excepted symbols do not).
    var bracket = -1
    var at = start
    while at < limit:
      if code[at] == '[':
        bracket = at
        break
      inc at
    if bracket >= 0:
      var bracketEnd = limit
      var depth = 0
      at = bracket
      while at < limit:
        if code[at] == '[': inc depth
        elif code[at] == ']':
          dec depth
          if depth == 0:
            bracketEnd = at
            break
        inc at
      var excepted = false
      for (subStart, subEnd) in splitItems(bracket + 1, bracketEnd):
        if excepted:
          continue
        let words = identsIn(subStart, subEnd)
        if "except" in words:
          excepted = true
          let before = words[0 ..< words.find("except")]
          if before.len > 0 and "as" notin before and
              normalizeIdent(before[^1]) == target:
            return true
        elif words.len > 0 and "as" notin words and
            normalizeIdent(words[^1]) == target:
          return true
      return false
    let words = identsIn(start, limit)
    if "except" in words:
      let before = words[0 ..< words.find("except")]
      return before.len > 0 and "as" notin before and
        normalizeIdent(before[^1]) == target
    words.len > 0 and "as" notin words and
      normalizeIdent(words[^1]) == target
  proc importBinds(keywordPos, afterKeyword: int): bool =
    let limit = statementEnd(keywordPos, afterKeyword)
    var excepted = false
    for (itemStart, itemEnd) in splitItems(afterKeyword, limit):
      if excepted:
        continue
      if "except" in identsIn(itemStart, itemEnd):
        excepted = true
      if importItemBinds(itemStart, itemEnd):
        return true
    false
  proc fromBinds(keywordPos, afterKeyword: int): bool =
    let limit = statementEnd(keywordPos, afterKeyword)
    var at = afterKeyword
    var moduleLast = ""
    var symbolsStart = -1
    while at < limit:
      if code[at] in IdentStartChars or code[at] == '`':
        let word = parseIdent(at)
        if word == "import":
          symbolsStart = at
          break
        if word.len > 0:
          moduleLast = word
      else:
        inc at
    if symbolsStart < 0:
      return false
    for (itemStart, itemEnd) in splitItems(symbolsStart, limit):
      let words = identsIn(itemStart, itemEnd)
      if words.len == 0:
        continue
      if words == @["nil"]:
        if moduleLast.len > 0 and
            normalizeIdent(moduleLast) == target:
          return true
      elif words.len < 2 or words[1] != "as":
        if normalizeIdent(words[0]) == target:
          return true
    false
  proc enumBinds(enumPos, afterEnum: int): bool =
    ## Whether an `enum` binds the target as a member. Members are
    ## comma- or newline-separated, on the `enum` line or on lines
    ## indented past it, each optionally carrying an `= value` (the
    ## value's identifiers are references, not members). A dedent
    ## to the `enum` line's indent ends the member list. Pure-enum
    ## members are not injected into scope, but are rejected too —
    ## fail-closed like the rest of the scan.
    let enumIndent = indentOf(lineStartOf(enumPos))
    var memberIndent = -1
    var expectingMember = true
    var depth = 0
    var at = afterEnum
    while at < code.len:
      let c = code[at]
      if c == '\n':
        var nextPos = at + 1
        while nextPos < code.len:
          var nextEnd = nextPos
          while nextEnd < code.len and code[nextEnd] != '\n':
            inc nextEnd
          if nextPos + indentOf(nextPos) < nextEnd:
            break
          nextPos = nextEnd + 1
        if nextPos >= code.len:
          return false
        let ind = indentOf(nextPos)
        if ind <= enumIndent:
          return false
        if memberIndent < 0 and expectingMember:
          memberIndent = ind
        if memberIndent >= 0 and ind == memberIndent:
          expectingMember = true
        at = nextPos + ind
      elif c in {'(', '[', '{'}:
        inc depth
        inc at
      elif c in {')', ']', '}'}:
        if depth > 0: dec depth
        inc at
      elif depth == 0 and c == ',':
        expectingMember = true
        inc at
      elif c in IdentStartChars or c == '`':
        let bound = parseIdent(at)
        if depth == 0 and expectingMember and bound.len > 0:
          if normalizeIdent(bound) == target:
            return true
          expectingMember = false
      else:
        inc at
    false
  var pos = 0
  while pos < code.len:
    if code[pos] in IdentStartChars:
      let wordStart = pos
      let word = parseIdent(pos)
      if word == "enum":
        if enumBinds(wordStart, pos):
          return true
      elif word in ["let", "var", "const", "type"] and
          sectionBinds(wordStart, pos):
        return true
      if word == "import":
        if importBinds(wordStart, pos):
          return true
      elif word == "from":
        if fromBinds(wordStart, pos):
          return true
      elif word == "as":
        # `except E as name` and `import module as name`: in Nim the
        # identifier after `as` is always a fresh binding, so no
        # context check is needed (fail-closed like the rest).
        var at = pos
        let bound = parseIdent(at)
        if bound.len > 0 and normalizeIdent(bound) == target:
          return true
      elif word == "lam":
        var at = pos
        skipWs(at)
        if at < code.len and code[at] == '(' and
            paramListBinds(at, ')', requireColon = true):
          return true
      elif word in bindingKeywords:
        var at = pos
        skipWs(at)
        if at < code.len and code[at] == '(':
          if word in routineKeywords:
            # Anonymous routine (or a routine type): the parenthesized
            # list is its parameters.
            if paramListBinds(at, ')'):
              return true
          else:
            inc at
            while at < code.len and code[at] != ')':
              let bound = parseIdent(at)
              if bound.len > 0 and normalizeIdent(bound) == target:
                return true
              skipWs(at)
              if at < code.len and code[at] == ',':
                inc at
              elif bound.len == 0:
                inc at
        else:
          while true:
            let bound = parseIdent(at)
            if bound.len == 0: break
            if normalizeIdent(bound) == target:
              return true
            skipWs(at)
            if at < code.len and code[at] == '*':
              inc at
              skipWs(at)
            if at < code.len and code[at] == ',':
              inc at
            else:
              break
          if word in routineKeywords:
            # Generic parameters, an optional pragma, then the
            # parameter list: `proc f[T](x: T)`, `proc f {.inline.}
            # (x: int)`. A routine with no parameter list binds
            # nothing here.
            skipWs(at)
            if at < code.len and code[at] == '[':
              if paramListBinds(at, ']'):
                return true
              var depth = 0
              while at < code.len:
                if code[at] == '[': inc depth
                elif code[at] == ']':
                  dec depth
                  if depth == 0:
                    inc at
                    break
                inc at
              skipWs(at)
            if at + 1 < code.len and code[at] == '{' and
                code[at + 1] == '.':
              while at + 1 < code.len and
                  not (code[at] == '.' and code[at + 1] == '}'):
                inc at
              at += 2
              skipWs(at)
            if at < code.len and code[at] == '(' and
                paramListBinds(at, ')'):
              return true
    else:
      inc pos
  false

proc includesUncheckedFile(code: string): bool =
  ## Whether `code` (comments/strings already blanked) contains a Nim
  ## `include` statement. `include` splices another file's contents
  ## into the document as if written there, and that file is never in
  ## the bundle — the bundle carries exactly one document — so an
  ## included definition (including one binding the accepted entry
  ## name) would ride on the proof's acceptance unchecked, or resolve
  ## against whatever file the consumer's environment happens to
  ## provide. Statement position only: the keyword at the start of a
  ## line (section-style included), or after `;`/`:` (`echo 1; include
  ## evil`, `when true: include evil`), followed by a module name, a
  ## string path (blanked to `""` by `documentCode`), or the indented
  ## section entries. A backtick-quoted `` `include` `` is an ordinary
  ## identifier, and a mention in a comment or string is blanked
  ## before this scan, so neither counts. Textual and fail-closed
  ## like the other document scans.
  var at = code.find("include")
  while at >= 0:
    let afterAt = at + "include".len
    let afterOk = afterAt >= code.len or code[afterAt] notin IdentChars
    var before = at - 1
    while before >= 0 and code[before] in {' ', '\t', '\r'}:
      dec before
    let statementPos = before < 0 or code[before] in {'\n', ';', ':'}
    var next = afterAt
    while next < code.len and code[next] in {' ', '\t', '\r'}:
      inc next
    let itemPos = next < code.len and
      (code[next] in IdentStartChars or code[next] in {'"', '\n'})
    if afterOk and statementPos and itemPos:
      return true
    at = code.find("include", at + 1)
  false

proc checkBundlePins*(bundle: Bundle) =
  ## The artifact and policy inside the bundle must name the bundled
  ## artifact/proof paths they pin; a mismatch is a malformed export, not
  ## something the consumer should have to discover. This does not
  ## authorize the policy: the consumer still compares its digest against
  ## a caller-pinned value from outside the bundle.
  let policy = parseJson(bundle.policy.source)
  let artifact = parseJson(bundle.artifact.source)
  if policy["artifact"]["path"].getStr() != bundle.artifact.path:
    raise newException(ValueError, "bundle artifact path does not match policy pin")
  if policy["spec"]["file"].getStr() != bundle.proofSource.path:
    raise newException(ValueError,
      "bundle proof source path does not match policy spec pin")
  if artifact["spec"]["file"].getStr() != bundle.proofSource.path:
    raise newException(ValueError,
      "bundle proof source path does not match artifact spec")
  # The bundled `.ep` closure must be exactly the closure the policy pins
  # in `sourceHashes`: no extra unpinned source materialized into the
  # consumer root (where the document could import unchecked definitions
  # the verdict never covered), and no pinned source missing. Hashes are
  # checked here too so the exporter refuses a stale closure; the strict
  # verifier re-checks them consumer-side regardless.
  let pinned = policy["sourceHashes"]
  if pinned.kind != JObject:
    raise newException(ValueError, "bundle policy sourceHashes must be an object")
  var bundled = initHashSet[string]()
  for f in @[bundle.proofSource] & bundle.sources:
    bundled.incl(f.path)
    if f.path notin pinned:
      raise newException(ValueError,
        "bundle source is not in the policy-pinned source closure: " & f.path)
    if pinned[f.path].getStr() != sha256Hex(f.source):
      raise newException(ValueError,
        "bundle source does not match policy-pinned hash: " & f.path)
  for path in pinned.keys:
    if path notin bundled:
      raise newException(ValueError,
        "bundle is missing a policy-pinned source: " & path)
  # The document must at least name the bundled proof source as an import
  # (spelled as the bundle path or relative to the document's directory).
  # Without this, a producer could swap in an unrelated Nim document and
  # refresh the receipt digest, and acceptance of the proof would read as
  # acceptance of that document. Symmetrically, every `.ep` file the
  # document imports must be part of the bundled, policy-pinned closure:
  # an import of anything else names unchecked definitions acceptance
  # never covered (or a file that will not exist in the consumer root).
  # This is a structural binding only: it does not compile the document
  # or verify host runtime semantics.
  #
  # The scan is textual and fails closed — an import spelling in a
  # comment or string is treated as an import too, rather than parsed
  # around — but it must not depend on exact spacing: the embedded block
  # macro works from Nim AST, so `import  "x.ep"` (extra spacing, tabs,
  # a line break) and a second comma-separated import
  # (`import "a.ep", "b.ep"`) elaborate exactly like `import "x.ep"`
  # while evading an exact-spelling search. Collect every string literal
  # in import position, however spelled, with Nim escapes decoded:
  # `import "lib/extra\x2eep"` names lib/extra.ep to the macro (it reads
  # the decoded strVal) but shows no `.ep` suffix to an undecoded scan.
  # Raw and triple-quoted spellings need no handling — the macro rejects
  # them as import paths.
  let docDir = bundle.document.path.rsplit('/', maxsplit = 1)
  let docDirStr = if docDir.len > 1: docDir[0] else: ""
  let proofSpellings = [bundle.proofSource.path,
    relativeBundlePath(docDirStr, bundle.proofSource.path)]
  var importsProof = false
  for spelling in documentImportSpellings(bundle.document.source):
    if spelling in proofSpellings:
      importsProof = true
    if spelling.endsWith(".ep") and spelling notin bundled and
        resolveBundleImport(docDirStr, spelling) notin bundled:
      raise newException(ValueError,
        "bundle document imports an .ep file outside the bundled " &
          "policy-pinned closure: " & spelling)
  if not importsProof:
    raise newException(ValueError,
      "bundle document does not import the bundled proof source: " &
        bundle.proofSource.path)
  # Importing the proof source is not enough: the document must also
  # reference the policy-pinned accepted implementation
  # (`projection.term`). Otherwise a document that imports the proof but
  # runs something unrelated entirely — a mismatched runtime entry, with
  # a refreshed receipt digest — would ride on the proof's acceptance.
  # The reference must be a bare reference in code: a mention in a
  # comment or string does not count, and neither does a member,
  # qualified, field-name, or named-argument mention (`box.entry`,
  # `Box(entry: 1)`, `f(entry = 1)`), which spells the name without
  # touching the accepted implementation. Like the import check this
  # is structural only; it does not compile the document or verify
  # that the reference is the entry point actually run.
  let entry = policy.getOrDefault("projection").getOrDefault("term").getStr()
  if entry.len == 0 or not entry.allCharsInSet(IdentChars):
    raise newException(ValueError,
      "bundle policy projection.term must name the accepted implementation")
  let docCode = documentCode(bundle.document.source)
  if not referencesIdentifier(docCode, entry):
    raise newException(ValueError,
      "bundle document does not reference the policy-pinned accepted " &
        "implementation: " & entry)
  # Referencing the entry name is not enough if the document binds that
  # name itself (`let mapThenLength = ...`, its own `proc`, a
  # parameter/`lam` binder of that name, or an import that binds it —
  # a module of that name or `from module import mapThenLength` — in
  # the host document or the embedded block): the reference then
  # resolves to the document's unchecked definition, the caller's
  # argument, or the imported module/symbol and acceptance rides on
  # code the proof never covered. Nim identifiers are
  # style-insensitive apart from the first letter, so a
  # `map_then_length` binding shadows
  # `mapThenLength` just the same and is rejected identically.
  if bindsIdentifier(docCode, entry):
    raise newException(ValueError,
      "bundle document shadows the policy-pinned accepted " &
        "implementation: " & entry)
  # An `include` splices a file that is never in the bundle into the
  # document: its definitions — including one binding the entry name —
  # are unchecked by the policy, and in the consumer root the include
  # resolves against whatever the environment provides. There is no
  # legitimate include target in a bundle (exactly one document is
  # carried), so the statement itself is rejected.
  if includesUncheckedFile(docCode):
    raise newException(ValueError,
      "bundle document includes a file outside the bundled " &
        "policy-pinned closure")
  # The document also may not introduce its own unchecked assumptions.
  # Postulates inside the pinned .ep closure are governed by the policy's
  # allowed assumptions, but a `postulate` declared in the Nim document
  # itself (or a trusted runtime directive, which asserts a host mapping
  # without the usual validation) was never checked against that policy:
  # with a refreshed receipt digest it would ride on the proof's
  # acceptance. The `bindPostulate*` family is the same hole one step
  # removed: block-level axioms binding a Nim procedure to a postulate
  # (raw-value and mutable variants included), so an unauthorized adapter
  # must be rejected even when the postulate it binds is policy-allowed.
  # A manual `elim` is a postulate-like constant — a Pi type with no
  # definition — and `red` adds computation rules trusted like an axiom,
  # so both are unchecked assumptions too. A document `runtimeCodec`
  # trusts its custom encoder/decoder behavior and a
  # `runtimeTypeWitness` trusts the Eponym-type/host-carrier
  # correspondence it selects (docs/trust-model.md), so both are
  # unauthorized adapters in a document the policy never covered;
  # `runtimeType`/`runtimeValue` stay allowed because the demonstrated
  # bundle document uses them. `elim`/`red` are matched in call form
  # (`elim(` / `red(`, any spacing) because the bare words are ordinary
  # identifiers a document may legitimately use. Like the import scan
  # this is textual and fails closed — the spelling in a comment or
  # string is rejected too. Longer names first so the error names the
  # exact directive (`bindPostulate` is a prefix of the rest of its
  # family).
  for assumption in ["bindPostulatePairTrusted", "bindPostulateMutable",
      "bindPostulateValue", "bindPostulatePair", "bindPostulate",
      "postulate", "runtimePairTrusted", "runtimeRecordTrusted",
      "runtimeCodec", "runtimeTypeWitness"]:
    var at = bundle.document.source.find(assumption)
    while at >= 0:
      let beforeOk = at == 0 or
        bundle.document.source[at - 1] notin IdentChars
      let afterAt = at + assumption.len
      let afterOk = afterAt >= bundle.document.source.len or
        bundle.document.source[afterAt] notin IdentChars
      if beforeOk and afterOk:
        raise newException(ValueError,
          "bundle document introduces an unchecked assumption not " &
            "covered by the policy: " & assumption)
      at = bundle.document.source.find(assumption, at + 1)
  for directive in ["elim", "red"]:
    var at = bundle.document.source.find(directive)
    while at >= 0:
      let beforeOk = at == 0 or
        bundle.document.source[at - 1] notin IdentChars
      var pos = at + directive.len
      if pos < bundle.document.source.len and
          bundle.document.source[pos] == '`':
        inc pos # backtick-quoted identifier: `elim`(...)
      while pos < bundle.document.source.len and
          bundle.document.source[pos] in {' ', '\t', '\r', '\n'}:
        inc pos
      if beforeOk and pos < bundle.document.source.len and
          bundle.document.source[pos] == '(':
        raise newException(ValueError,
          "bundle document introduces an unchecked assumption not " &
            "covered by the policy: " & directive)
      at = bundle.document.source.find(directive, at + 1)

proc bundleFileToJson*(f: BundleFile): JsonNode =
  %*{"path": f.path, "source": f.source}

proc bundleToJson*(bundle: Bundle): JsonNode =
  var sources = newJArray()
  for f in bundle.sources:
    sources.add(bundleFileToJson(f))
  %*{
    "schema": BundleSchema,
    "document": bundleFileToJson(bundle.document),
    "proofSource": bundleFileToJson(bundle.proofSource),
    "artifact": bundleFileToJson(bundle.artifact),
    "policy": bundleFileToJson(bundle.policy),
    "sources": sources,
    "producerReceipt": bundle.receipt
  }
