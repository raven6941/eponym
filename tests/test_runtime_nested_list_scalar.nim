## Issue #734: recursively validate Nat domains inside mapped List payloads.

import runtime_nested_list_scalar
import ../src/eponym/eponym_embed

let valid = scalarListBox(2, @[4, 5])
doAssert scalarListBoxIdentity(2, valid).runtimeIndexedFamilyConstructor == 0

var invalidRejected = false
var invalid = valid
var payload = runtimeIndexedFamilyPayload(invalid)
payload.field0[1] = -1
invalid.testSetRuntimeIndexedFamilyPayload(payload)
try:
  discard scalarListBoxIdentity(2, invalid)
except ValueError:
  invalidRejected = true
doAssert invalidRejected,
  "reject a host-mutated negative Nat nested in a List payload"

echo "test_runtime_nested_list_scalar: passed"
