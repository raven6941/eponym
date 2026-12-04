// Issue #579: Nim hover reports the signature and trust context selected by
// the enclosing eponymBlock's real runtime mappings.
const vscode = require("vscode");
const assert = require("assert");
const path = require("path");

async function run() {
  if (!process.env.EPONYM_TEST_LSP) {
    console.log("[integration] SKIP 06-nim-boundary-hover.js: EPONYM_TEST_LSP is unset");
    return;
  }
  const fixture = path.join(__dirname, "..", "..", "fixtures", "nim_boundary_hover.nim");
  const doc = await vscode.workspace.openTextDocument(fixture);
  await vscode.window.showTextDocument(doc);
  const position = new vscode.Position(9, 8); // `identity` on line 10
  const deadline = Date.now() + 30000; // first hover compiles the metadata sidecar
  let hovers = [];
  while (Date.now() < deadline) {
    hovers = await vscode.commands.executeCommand(
      "vscode.executeHoverProvider", doc.uri, position
    );
    if (hovers && hovers.length > 0) break;
    await new Promise((resolve) => setTimeout(resolve, 250));
  }
  assert.ok(hovers && hovers.length > 0, "embedded Nim hover provider returned no hover");
  const markdown = hovers.flatMap((hover) => hover.contents).map((content) =>
    typeof content === "string" ? content : content.value
  ).join("\n");
  assert.ok(markdown.includes("proc identity(x: int): int"),
    `missing actual Nim signature: ${markdown}`);
  assert.ok(markdown.includes("runtimeType(Int, int)"),
    `missing mapping trust boundary: ${markdown}`);
  assert.ok(markdown.includes("bindPostulate(unsafe, unsafeHost)"),
    `missing transitive postulate trust boundary: ${markdown}`);
}

module.exports = { run };
