// Issue #579: definition hover travels through the extension's registered
// VS Code provider and the real Eponym LSP process.
const vscode = require("vscode");
const assert = require("assert");
const path = require("path");

async function run() {
  if (!process.env.EPONYM_TEST_LSP) {
    console.log("[integration] SKIP 05-definition-hover.js: EPONYM_TEST_LSP is unset");
    return;
  }
  const fixture = path.join(__dirname, "..", "..", "fixtures", "trust-hover.ep");
  const doc = await vscode.workspace.openTextDocument(fixture);
  await vscode.window.showTextDocument(doc);
  const position = new vscode.Position(2, 6); // `wraps`
  const deadline = Date.now() + 20000;
  let hovers = [];
  while (Date.now() < deadline) {
    hovers = await vscode.commands.executeCommand(
      "vscode.executeHoverProvider", doc.uri, position
    );
    if (hovers && hovers.length > 0) break;
    await new Promise((resolve) => setTimeout(resolve, 250));
  }
  assert.ok(hovers && hovers.length > 0, "definition hover provider returned no hover");
  const markdown = hovers.flatMap((hover) => hover.contents).map((content) =>
    typeof content === "string" ? content : content.value
  ).join("\n");
  assert.ok(markdown.includes("**Eponym type:**"), `missing checked type: ${markdown}`);
  assert.ok(markdown.includes("Postulate `unchecked`"), `missing trust dependency: ${markdown}`);
  assert.ok(markdown.includes("**Nim boundary:** unavailable"),
    `missing honest standalone boundary limitation: ${markdown}`);
}

module.exports = { run };
