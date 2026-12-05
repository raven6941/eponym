// Scenario 1 (#502/#579): the extension activates on standalone .ep files
// and stays active for later scenarios.
const vscode = require("vscode");
const assert = require("assert");
const path = require("path");

const EXT_ID = "raven6941.eponym-sheds";

async function run() {
  const ext = vscode.extensions.getExtension(EXT_ID);
  assert.ok(ext, `extension ${EXT_ID} is not installed in the test host`);

  // Do NOT call ext.activate() directly: opening a .ep file must activate
  // through its contributed Eponym language.
  const fixture = path.join(__dirname, "..", "..", "fixtures", "hello.ep");
  const doc = await vscode.workspace.openTextDocument(fixture);
  await vscode.window.showTextDocument(doc);

  // Activation is async; poll briefly instead of sleeping a fixed time.
  const deadline = Date.now() + 15000;
  while (!ext.isActive && Date.now() < deadline) {
    await new Promise((r) => setTimeout(r, 250));
  }
  assert.strictEqual(doc.languageId, "eponym", "the .ep fixture uses Eponym language mode");
  assert.ok(ext.isActive, "extension did not activate on opening a .ep file");
}

module.exports = { run };
