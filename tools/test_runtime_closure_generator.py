#!/usr/bin/env python3
"""Generate a small contract-derived closure matrix and compile/run it.

This is deliberately independent of the production representation analyzer:
the expected supported constructors are the finite grammar below, copied
from docs/runtime-fragment-contract.md.  The seed and selected type paths are
printed so failures can be reproduced and the case set reduced.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
SEED = 581_20261214
MAX_DEPTH = 3
SAMPLED_CASES_PER_DEEP_LEVEL = 8
GENERIC_PATHS = {
    "List[Option[Nat]]",
    "Option[List[Nat]]",
    "List[Sig(Nat, Bool)]",
    "List[Option[List[Nat]]]",
    "Sig(List[Option[Nat]], Option[List[Bool]])",
}
@dataclass(frozen=True, order=True)
class Ty:
    form: str
    args: tuple[Ty, ...] = ()

    @property
    def depth(self) -> int:
        return 0 if not self.args else 1 + max(arg.depth for arg in self.args)

    def eponym(self) -> str:
        if self.form in {"Nat", "Bool"}:
            return self.form
        if self.form in {"List", "Option"}:
            return f"{self.form}[{self.args[0].eponym()}]"
        return f"Sig({self.args[0].eponym()}, {self.args[1].eponym()})"

    def type_argument(self) -> str:
        """Term-level application spelling used for an implicit type arg."""
        if self.form in {"Nat", "Bool"}:
            return self.form
        if self.form in {"List", "Option"}:
            return f"({self.form} {self.args[0].type_argument()})"
        return (f"(Sig(a: {self.args[0].type_argument()}, "
                f"{self.args[1].type_argument()}))")

    def nim_type(self, direct: bool) -> str:
        """Host carrier used to instantiate a generic boundary helper."""
        if self.form == "Nat":
            return "int"
        if self.form == "Bool":
            return "int" if direct else "bool"
        if self.form == "List":
            return f"seq[{self.args[0].nim_type(direct)}]"
        if self.form == "Option":
            return f"Option[{self.args[0].nim_type(direct)}]"
        left, right = self.args
        return (f"tuple[first: {left.nim_type(direct)}, "
                f"second: {right.nim_type(direct)}]")

    def has(self, leaf: str) -> bool:
        return self.form == leaf or any(arg.has(leaf) for arg in self.args)

    def valid(self, direct: bool) -> str:
        if self.form == "Nat":
            return "2"
        if self.form == "Bool":
            return "1" if direct else "true"
        if self.form == "List":
            return f"@[{self.args[0].valid(direct)}]"
        if self.form == "Option":
            return f"some({self.args[0].valid(direct)})"
        return f"({self.args[0].valid(direct)}, {self.args[1].valid(direct)})"

    def invalid(self, leaf: str, direct: bool) -> str:
        if self.form == leaf:
            if leaf == "Nat":
                return "-1"
            if leaf == "Bool" and direct:
                return "2"
        if self.form in {"List", "Option"} and self.args[0].has(leaf):
            child = self.args[0].invalid(leaf, direct)
            return f"@[{child}]" if self.form == "List" else f"some({child})"
        if self.form == "Sigma":
            left, right = self.args
            if left.has(leaf):
                return f"({left.invalid(leaf, direct)}, {right.valid(direct)})"
            if right.has(leaf):
                return f"({left.valid(direct)}, {right.invalid(leaf, direct)})"
        raise ValueError(f"no invalid {leaf} payload in {self.eponym()}")


def grammar(max_depth: int) -> list[Ty]:
    """Finite test grammar: Nat, Bool, List, Option, nondependent Sigma."""
    by_depth: list[list[Ty]] = [[Ty("Nat"), Ty("Bool")]]
    for depth in range(1, max_depth + 1):
        previous = [ty for level in by_depth[:depth] for ty in level]
        current: set[Ty] = set()
        current.update(Ty(form, (ty,)) for form in ("List", "Option")
                       for ty in previous if ty.depth + 1 == depth)
        current.update(Ty("Sigma", (left, right))
                       for left in previous for right in previous
                       if max(left.depth, right.depth) + 1 == depth)
        by_depth.append(sorted(current))
    return [ty for level in by_depth for ty in level]


def selected_types() -> list[Ty]:
    all_types = grammar(MAX_DEPTH)
    shallow = [ty for ty in all_types if ty.depth < 2]
    mandatory_by_depth = {
        2: {
            "List[Option[Nat]]", "Option[List[Nat]]", "Option[List[Bool]]",
            "List[Sig(Nat, Bool)]", "Option[Sig(Nat, Bool)]",
            "Sig(List[Nat], Option[Bool])", "Sig(Option[Bool], List[Nat])",
        },
        3: {
            "List[Option[List[Nat]]]",
            "Option[List[Sig(Bool, Nat)]]",
            "List[Sig(List[Nat], Option[Bool])]",
            "Sig(List[Option[Nat]], Option[List[Bool]])",
        },
    }
    selected = list(shallow)
    for depth in range(2, MAX_DEPTH + 1):
        candidates = [ty for ty in all_types if ty.depth == depth]
        paths = mandatory_by_depth[depth]
        mandatory = [ty for ty in candidates if ty.eponym() in paths]
        if {ty.eponym() for ty in mandatory} != paths:
            raise AssertionError(f"missing required depth-{depth} grammar path")
        remaining = [ty for ty in candidates if ty.eponym() not in paths]
        # Stable Fisher-Yates driven by a tiny explicit LCG. Python's random
        # module is intentionally avoided so selection is version-independent.
        state = (SEED + depth * 0x9E3779B9) & 0xFFFFFFFF
        for i in range(len(remaining) - 1, 0, -1):
            state = (1664525 * state + 1013904223) & 0xFFFFFFFF
            j = state % (i + 1)
            remaining[i], remaining[j] = remaining[j], remaining[i]
        sampled = remaining[:SAMPLED_CASES_PER_DEEP_LEVEL]
        selected.extend(mandatory + sorted(sampled))
    return selected


def nim_source(cases: list[Ty]) -> str:
    list_cases = [(i, ty) for i, ty in enumerate(cases)
                  if ty.form == "List"]
    lines = [
        "import std/[options, strutils]",
        "import eponym_mac",
        "",
        "type OptionalNatToNat = proc(x: Option[int]): int {.closure.}",
        "",
        "eponymBlock:",
        '  import "../../lib/nat.ep"',
        '  import "../../lib/bool.ep"',
        '  import "../../lib/list.ep"',
        '  import "../../lib/option.ep"',
        "  runtimeType(Nat, int)",
        "  runtimeType(Bool, int)",
        "  runtimeList(List)",
        "  runtimeOption(Option)",
    ]
    for ty in cases:
        if ty.eponym() not in GENERIC_PATHS:
            continue
        seen_host_types: set[str] = set()
        for direct in (False, True):
            host_type = ty.nim_type(direct)
            if host_type in seen_host_types:
                continue
            seen_host_types.add(host_type)
            lines.append(
                f"  runtimeTypeWitness({ty.eponym()}, {host_type})")
    for i, ty in enumerate(cases):
        surface = ty.eponym()
        lines += [f"  proc identity_{i}(value: {surface}): {surface} = value"]
    lines += [
        "  proc generatedGenericListIdentity[A: Univ](xs: List[A]): List[A] = xs",
    ]
    lines += ["  proc generatedListLength(values: List Nat): Nat = length Nat values"]
    lines += [
        "  proc generatedNestedAppend(xs: List[Option[Nat]], ys: List[Option[Nat]]): List[Option[Nat]] =",
        "    append (Option Nat) xs ys",
        "  proc generatedNestedMap(xs: List[Option[Nat]],",
        "      f: Pi(x: Option[Nat], Nat)): List[Nat] =",
        "    map (Option Nat) Nat f xs",
        "  proc generatedGenericListAppend[A: Univ](xs, ys: List[A]): List[A] =",
        "    append A xs ys",
    ]
    # Cross the standard List append helper with each selected child shape.
    # Identity transport above alone does not establish that a child can flow
    # through an eliminator-backed operation.
    for i, ty in list_cases:
        elem = ty.args[0]
        lines += [
            f"  proc generatedListAppend_{i}(left, right: {ty.eponym()}): {ty.eponym()} =",
            f"    append {elem.type_argument()} left right",
            f"  proc generatedListMap_{i}(values: {ty.eponym()},",
            f"      f: Pi(x: {elem.eponym()}, {elem.eponym()})): {ty.eponym()} =",
            f"    map {elem.type_argument()} {elem.type_argument()} f values",
        ]
    lines += ["  requireCompiled()", "", "when isMainModule:"]
    for i, ty in enumerate(cases):
        lines += [
            f"  # seed={SEED} type={ty.eponym()} boundary=typed/direct operation=identity",
            f"  let typed_{i} = {ty.valid(direct=False)}",
            f"  let direct_{i} = {ty.valid(direct=True)}",
            f"  doAssert identity_{i}(typed_{i}) == typed_{i}",
            f"  doAssert eponymCompiledRepr_identity_{i}(direct_{i}) == direct_{i}",
        ]
        if ty.has("Nat"):
            lines += [
                "  block:",
                "    var rejected = false",
                f"    try: discard identity_{i}({ty.invalid('Nat', False)})",
                "    except ValueError as err: rejected = err.msg.contains(\"runtime Nat cannot be negative\")",
                f"    doAssert rejected, \"seed={SEED} type={ty.eponym()} boundary=typed invalid=Nat\"",
                "  block:",
                "    var rejected = false",
                f"    try: discard eponymCompiledRepr_identity_{i}({ty.invalid('Nat', True)})",
                "    except ValueError as err: rejected = err.msg.contains(\"runtime Nat cannot be negative\")",
                f"    doAssert rejected, \"seed={SEED} type={ty.eponym()} boundary=direct invalid=Nat\"",
            ]
        if ty.has("Bool"):
            lines += [
                "  block:",
                "    var rejected = false",
                f"    try: discard eponymCompiledRepr_identity_{i}({ty.invalid('Bool', True)})",
                "    except ValueError as err: rejected = err.msg.contains(\"runtime Bool integer payload must be 0 or 1\")",
                f"    doAssert rejected, \"seed={SEED} type={ty.eponym()} boundary=direct invalid=Bool\"",
            ]
    for i, ty in enumerate(cases):
        if ty.eponym() not in GENERIC_PATHS:
            continue
        lines += [
            f"  # generic List[A] boundary; A={ty.eponym()}",
            f"  let generic_typed_{i} = @[{ty.valid(direct=False)}]",
            f"  let generic_direct_{i} = @[{ty.valid(direct=True)}]",
            f"  doAssert generatedGenericListIdentity[{ty.nim_type(direct=False)}](generic_typed_{i}) == generic_typed_{i}",
            f"  doAssert eponymCompiledRepr_generatedGenericListIdentity[{ty.nim_type(direct=True)}](generic_direct_{i}) == generic_direct_{i}",
        ]
        if ty.eponym() == "Option[List[Nat]]":
            lines += [
                "  var generic_mutated = @[some(@[2])]",
                "  discard eponymCompiledRepr_generatedGenericListIdentity[Option[seq[int]]](generic_mutated)",
                "  generic_mutated[0].get[0] = -1",
                "  var generic_rejected = false",
                "  try: discard eponymCompiledRepr_generatedGenericListIdentity[Option[seq[int]]](generic_mutated)",
                "  except ValueError as err: generic_rejected = err.msg.contains(\"runtime Nat cannot be negative\")",
                "  doAssert generic_rejected, \"generic nested List boundary revalidates after mutation\"",
            ]
    for i, ty in list_cases:
        elem = ty.args[0]
        for direct in (False, True):
            suffix = "direct" if direct else "typed"
            call = (f"eponymCompiledRepr_generatedListAppend_{i}"
                    if direct else f"generatedListAppend_{i}")
            map_call = (f"eponymCompiledRepr_generatedListMap_{i}"
                        if direct else f"generatedListMap_{i}")
            host_type = elem.nim_type(direct)
            item = elem.valid(direct)
            lines += [
                f"  # seed={SEED} type={ty.eponym()} operation=append boundary={suffix}",
                f"  let append_left_{i}_{suffix} = @[{item}]",
                f"  let append_right_{i}_{suffix} = @[{item}]",
                f"  doAssert {call}(append_left_{i}_{suffix}, append_right_{i}_{suffix}) == append_left_{i}_{suffix} & append_right_{i}_{suffix}",
            ]
            lines += [
                f"  # seed={SEED} type={ty.eponym()} operation=map(identity) boundary={suffix}",
                f"  let map_input_{i}_{suffix} = @[{item}]",
                f"  let map_callback_{i}_{suffix}: proc(x: {host_type}): {host_type} {{.closure.}} = proc(x: {host_type}): {host_type} = x",
                f"  doAssert {map_call}(map_input_{i}_{suffix}, map_callback_{i}_{suffix}) == map_input_{i}_{suffix}",
            ]
            if elem.has("Nat"):
                bad_result = elem.invalid("Nat", direct)
                lines += [
                    "  block:",
                    "    var rejected = false",
                    f"    let bad_map_callback: proc(x: {host_type}): {host_type} {{.closure.}} = proc(x: {host_type}): {host_type} = {bad_result}",
                    f"    try: discard {map_call}(@[{item}], bad_map_callback)",
                    "    except ValueError as err: rejected = err.msg.contains(\"runtime Nat cannot be negative\")",
                    f"    doAssert rejected, \"seed={SEED} type={ty.eponym()} operation=map boundary={suffix} invalid=result-Nat\"",
                ]
            if direct and elem.has("Bool"):
                bad_result = elem.invalid("Bool", True)
                lines += [
                    "  block:",
                    "    var rejected = false",
                    f"    let bad_bool_map_callback: proc(x: {host_type}): {host_type} {{.closure.}} = proc(x: {host_type}): {host_type} = {bad_result}",
                    f"    try: discard {map_call}(@[{item}], bad_bool_map_callback)",
                    "    except ValueError as err: rejected = err.msg.contains(\"runtime Bool integer payload must be 0 or 1\")",
                    f"    doAssert rejected, \"seed={SEED} type={ty.eponym()} operation=map boundary={suffix} invalid=result-Bool\"",
                ]
            if elem.has("Nat"):
                bad = elem.invalid("Nat", direct)
                lines += [
                    "  block:",
                    "    var rejected = false",
                    f"    try: discard {call}(@[{bad}], @[])",
                    "    except ValueError as err: rejected = err.msg.contains(\"runtime Nat cannot be negative\")",
                    f"    doAssert rejected, \"seed={SEED} type={ty.eponym()} operation=append boundary={suffix} invalid=Nat\"",
                ]
    for i, ty in enumerate(cases):
        if ty.eponym() not in GENERIC_PATHS:
            continue
        for direct in (False, True):
            suffix = "direct" if direct else "typed"
            host_type = ty.nim_type(direct)
            item = ty.valid(direct)
            call = ("eponymCompiledRepr_generatedGenericListAppend"
                    if direct else "generatedGenericListAppend")
            lines += [
                f"  # generic append; A={ty.eponym()} boundary={suffix}",
                f"  let generic_append_left_{i}_{suffix} = @[{item}]",
                f"  let generic_append_right_{i}_{suffix} = @[{item}]",
                f"  doAssert {call}[{host_type}](generic_append_left_{i}_{suffix}, generic_append_right_{i}_{suffix}) == generic_append_left_{i}_{suffix} & generic_append_right_{i}_{suffix}",
            ]
    lines += [
        "  doAssert generatedListLength(@[]) == 0",
        "  doAssert generatedListLength(@[1, 2, 3]) == 3",
        "  doAssert eponymCompiledRepr_generatedListLength(@[]) == 0",
        "  doAssert eponymCompiledRepr_generatedListLength(@[4, 5]) == 2",
        "  let append_left = @[some(1), none(int)]",
        "  let append_right = @[some(2)]",
        "  let append_expected = @[some(1), none(int), some(2)]",
        "  doAssert generatedNestedAppend(append_left, append_right) == append_expected",
        "  doAssert eponymCompiledRepr_generatedNestedAppend(append_left, append_right) == append_expected",
        "  var mutated_append_input = @[some(1)]",
        "  discard generatedNestedAppend(mutated_append_input, @[])",
        "  mutated_append_input[0] = some(-1)",
        "  var append_rejected = false",
        "  try: discard eponymCompiledRepr_generatedNestedAppend(mutated_append_input, @[])",
        "  except ValueError as err: append_rejected = err.msg.contains(\"runtime Nat cannot be negative\")",
        "  doAssert append_rejected, \"List[Option[Nat]] append revalidates nested Nat after mutation\"",
        "  let nested_values = @[some(1), none(int), some(3)]",
        "  let nestedProject: OptionalNatToNat = proc(value: Option[int]): int =",
        "    if value.isSome: value.get else: 0",
        "  doAssert generatedNestedMap(nested_values, nestedProject) == @[1, 0, 3]",
        "  doAssert eponymCompiledRepr_generatedNestedMap(nested_values, nestedProject) == @[1, 0, 3]",
        "  let capturedOffset = 4",
        "  let capturedProject: OptionalNatToNat = proc(value: Option[int]): int =",
        "    if value.isSome: value.get + capturedOffset else: capturedOffset",
        "  doAssert generatedNestedMap(nested_values, capturedProject) == @[5, 4, 7]",
        "  doAssert eponymCompiledRepr_generatedNestedMap(nested_values, capturedProject) == @[5, 4, 7]",
        "  let invalidProject: OptionalNatToNat = proc(value: Option[int]): int = -1",
        "  var typed_callback_result_rejected = false",
        "  try: discard generatedNestedMap(nested_values, invalidProject)",
        "  except ValueError as err: typed_callback_result_rejected = err.msg.contains(\"runtime Nat cannot be negative\")",
        "  doAssert typed_callback_result_rejected, \"typed nested callback results are validated\"",
        "  var direct_callback_result_rejected = false",
        "  try: discard eponymCompiledRepr_generatedNestedMap(nested_values, invalidProject)",
        "  except ValueError as err: direct_callback_result_rejected = err.msg.contains(\"runtime Nat cannot be negative\")",
        "  doAssert direct_callback_result_rejected, \"direct nested callback results are validated\"",
        "  var mutated_length_input = @[1]",
        "  discard eponymCompiledRepr_generatedListLength(mutated_length_input)",
        "  mutated_length_input[0] = -1",
        "  var length_rejected = false",
        "  try: discard eponymCompiledRepr_generatedListLength(mutated_length_input)",
        "  except ValueError as err: length_rejected = err.msg.contains(\"runtime Nat cannot be negative\")",
        "  doAssert length_rejected, \"List[Nat] length revalidates after host mutation\"",
    ]
    # Explicitly mutate host sequences after a successful call. This pins
    # revalidation on every public call rather than relying on old checks.
    nat_list = next(i for i, ty in enumerate(cases)
                    if ty.eponym() == "List[Nat]")
    bool_list = next(i for i, ty in enumerate(cases)
                     if ty.eponym() == "List[Bool]")
    lines += [
        "  var typed_mutated_nat = @[2]",
        f"  discard identity_{nat_list}(typed_mutated_nat)",
        "  typed_mutated_nat[0] = -1",
        "  var nat_rejected = false",
        f"  try: discard identity_{nat_list}(typed_mutated_nat)",
        "  except ValueError as err: nat_rejected = err.msg.contains(\"runtime Nat cannot be negative\")",
        "  doAssert nat_rejected, \"typed List[Nat] is revalidated after mutation\"",
        "  var direct_mutated_bool = @[1]",
        f"  discard eponymCompiledRepr_identity_{bool_list}(direct_mutated_bool)",
        "  direct_mutated_bool[0] = 2",
        "  var bool_rejected = false",
        f"  try: discard eponymCompiledRepr_identity_{bool_list}(direct_mutated_bool)",
        "  except ValueError as err: bool_rejected = err.msg.contains(\"runtime Bool integer payload must be 0 or 1\")",
        "  doAssert bool_rejected, \"direct List[Bool] is revalidated after mutation\"",
        f'  echo "runtime closure generator passed: seed={SEED}, cases={len(cases)}, operations={len(list_cases)}xList.append+{len(list_cases)}xList.map(identity;invalid-result)+typed/direct+{sum(ty.form == "List" for ty in cases)}xList.map(Option[Nat])+{sum(ty.form == "List" for ty in cases)}xList.length+5xgeneric-List[A]-append+List[Option[Nat]].map(callback)+generic-identity+8ximported-generic-List.map(identity;Option[Nat]-result;witness-checked;typed/direct)+imported-generic-map-chain(2/3/4/8-stages;heterogeneous;4096-values)"',
    ]
    return "\n".join(lines) + "\n"


def map_result_source(ty: Ty) -> str:
    """Compile one alternate-result map shape in its own macro budget."""
    elem = ty.args[0]
    lines = [
        "import std/[options, strutils]",
        "import eponym_mac",
        "",
        "eponymBlock:",
        '  import "../../lib/nat.ep"',
        '  import "../../lib/bool.ep"',
        '  import "../../lib/list.ep"',
        '  import "../../lib/option.ep"',
        "  runtimeType(Nat, int)",
        "  runtimeType(Bool, int)",
        "  runtimeList(List)",
        "  runtimeOption(Option)",
        "  runtimeTypeWitness(Option[Nat], Option[int])",
        f"  proc generatedMapOptionNat(values: {ty.eponym()},",
        f"      f: Pi(x: {elem.eponym()}, Option[Nat])): List[Option[Nat]] =",
        f"    map {elem.type_argument()} (Option Nat) f values",
        "  requireCompiled()",
        "",
        "when isMainModule:",
    ]
    for direct in (False, True):
        boundary = "direct" if direct else "typed"
        host_type = elem.nim_type(direct)
        callback = f"map_{boundary}_callback"
        call = ("eponymCompiledRepr_generatedMapOptionNat"
                if direct else "generatedMapOptionNat")
        item = elem.valid(direct)
        lines += [
            f"  # seed={SEED} type={ty.eponym()} operation=map(Option[Nat]) boundary={boundary}",
            f"  let {callback}: proc(x: {host_type}): Option[int] {{.closure.}} = proc(x: {host_type}): Option[int] = some(2)",
            f"  doAssert {call}(@[{item}], {callback}) == @[some(2)]",
            "  block:",
            "    var rejected = false",
            f"    let invalid_map_callback: proc(x: {host_type}): Option[int] {{.closure.}} = proc(x: {host_type}): Option[int] = some(-1)",
            f"    try: discard {call}(@[{item}], invalid_map_callback)",
            "    except ValueError as err: rejected = err.msg.contains(\"runtime Nat cannot be negative\")",
            f"    doAssert rejected, \"seed={SEED} type={ty.eponym()} operation=map(Option[Nat]) boundary={boundary} invalid=result-Nat\"",
        ]
    return "\n".join(lines) + "\n"


def list_length_source(ty: Ty) -> str:
    """Compile a List length fold over one independently selected element."""
    elem = ty.args[0]
    lines = [
        "import std/[options, strutils]",
        "import eponym_mac",
        "",
        "eponymBlock:",
        '  import "../../lib/nat.ep"',
        '  import "../../lib/bool.ep"',
        '  import "../../lib/list.ep"',
        '  import "../../lib/option.ep"',
        "  runtimeType(Nat, int)",
        "  runtimeType(Bool, int)",
        "  runtimeList(List)",
        "  runtimeOption(Option)",
    ]
    if ty.eponym() in GENERIC_PATHS:
        seen_host_types: set[str] = set()
        for direct in (False, True):
            host_type = ty.nim_type(direct)
            if host_type in seen_host_types:
                continue
            seen_host_types.add(host_type)
            lines.append(
                f"  runtimeTypeWitness({ty.eponym()}, {host_type})")
    lines += [
        f"  proc generatedListLengthForShape(values: {ty.eponym()}): Nat =",
        f"    length {elem.type_argument()} values",
        "  requireCompiled()",
        "",
        "when isMainModule:",
    ]
    for direct in (False, True):
        boundary = "direct" if direct else "typed"
        call = ("eponymCompiledRepr_generatedListLengthForShape"
                if direct else "generatedListLengthForShape")
        item = elem.valid(direct)
        lines += [
            f"  # seed={SEED} type={ty.eponym()} operation=length boundary={boundary}",
            f"  doAssert {call}(@[{item}]) == 1",
        ]
        if elem.has("Nat"):
            bad_nat = elem.invalid("Nat", direct)
            lines += [
                "  block:",
                "    var rejected = false",
                f"    try: discard {call}(@[{bad_nat}])",
                "    except ValueError as err: rejected = err.msg.contains(\"runtime Nat cannot be negative\")",
                f"    doAssert rejected, \"seed={SEED} type={ty.eponym()} operation=length boundary={boundary} invalid=Nat\"",
            ]
        if direct and elem.has("Bool"):
            bad_bool = elem.invalid("Bool", True)
            lines += [
                "  block:",
                "    var rejected = false",
                f"    try: discard {call}(@[{bad_bool}])",
                "    except ValueError as err: rejected = err.msg.contains(\"runtime Bool integer payload must be 0 or 1\")",
                f"    doAssert rejected, \"seed={SEED} type={ty.eponym()} operation=length boundary=direct invalid=Bool\"",
            ]
    return "\n".join(lines) + "\n"


def imported_producer_source() -> str:
    """A producer module exporting a generic callback helper."""
    lines = [
        "import std/options",
        "import eponym_mac",
        "",
        "eponymBlock:",
        '  import "../../lib/nat.ep"',
        '  import "../../lib/bool.ep"',
        '  import "../../lib/list.ep"',
        '  import "../../lib/option.ep"',
        "  runtimeType(Nat, int)",
        "  runtimeType(Bool, int)",
        "  runtimeList(List)",
        "  runtimeOption(Option)",
        "  runtimeTypeWitness(Option[Nat], Option[int])",
        "  proc importedListChain(xs: List[Nat]): Nat =",
        "    length Nat (append Nat (map Nat Nat (lam(x: Nat) => suc x) xs) xs)",
        "  proc importedOptChain(o: Option[Nat]): Option[Nat] =",
        "    optionElim[Nat, lam(v: Option[Nat]) => Option[Nat]]"
        "(none[Nat](), lam(v: Nat) => some[Nat](suc v), o)",
        "  proc importedListOptChain(xs: List[Option[Nat]]): List[Nat] =",
        "    map (Option Nat) Nat (lam(o: Option[Nat]) => "
        "optionElim[Nat, lam(v: Option[Nat]) => Nat]"
        "(zero, lam(v: Nat) => v, o)) (append (Option Nat) xs xs)",
        "  proc importedGenericChain[A: Univ](f: Pi(x: A, A),",
        "      xs: List[A]): List[A] =",
        "    append A (map A A f xs) xs",
        "  proc importedGenericMapThen[A: Univ, B: Univ, C: Univ](",
        "      f: Pi(x: A, B), g: Pi(x: B, C), xs: List[A]): List[C] =",
        "    map B C g (map A B f xs)",
        "  proc importedGenericMapThenAgain[A: Univ, B: Univ, C: Univ](",
        "      f: Pi(x: A, B), g: Pi(x: B, C), xs: List[A]): List[C] =",
        "    importedGenericMapThen[A, B, C](f, g, xs)",
        "  proc importedGenericMapThree[A: Univ, B: Univ, C: Univ, D: Univ](",
        "      f: Pi(x: A, B), g: Pi(x: B, C), h: Pi(x: C, D),",
        "      xs: List[A]): List[D] =",
        "    map C D h (importedGenericMapThen[A, B, C](f, g, xs))",
        "  proc importedGenericMapThreeAgain[A: Univ, B: Univ, C: Univ, D: Univ](",
        "      f: Pi(x: A, B), g: Pi(x: B, C), h: Pi(x: C, D),",
        "      xs: List[A]): List[D] =",
        "    importedGenericMapThree[A, B, C, D](f, g, h, xs)",
    ]
    # Generate deeper imported helper chains from a numeric depth. The depth-8
    # helper composes two imported depth-4 helpers, so this covers transitive
    # generic callback closure as well as a longer Pi telescope.
    for depth in (4, 8):
        type_vars = [f"A{i}" for i in range(depth + 1)]
        generic_params = ", ".join(f"{name}: Univ" for name in type_vars)
        callback_params = ", ".join(
            f"f{i}: Pi(x: {type_vars[i]}, {type_vars[i + 1]})"
            for i in range(depth))
        signature = f"[{generic_params}]"
        params = f"{callback_params}, xs: List[{type_vars[0]}]"
        name = f"importedGenericMapChain{depth}"
        if depth == 4:
            body = f"map {type_vars[3]} {type_vars[4]} f3 ("
            for i in range(2, -1, -1):
                body += f"map {type_vars[i]} {type_vars[i + 1]} f{i} ("
            body += "xs" + ")" * 4
        else:
            first_types = ", ".join(type_vars[:5])
            second_types = ", ".join(type_vars[4:])
            first_callbacks = ", ".join(f"f{i}" for i in range(4))
            second_callbacks = ", ".join(f"f{i}" for i in range(4, 8))
            body = (
                f"importedGenericMapChain4[{second_types}]({second_callbacks}, "
                f"importedGenericMapChain4[{first_types}]({first_callbacks}, xs))"
            )
        lines += [
            f"  proc {name}{signature}({params}): List[{type_vars[-1]}] =",
            f"    {body}",
        ]
    lines += [
        "  proc importedGenericListMap[A: Univ, B: Univ](f: Pi(x: A, B),",
        "      xs: List[A]): List[B] =",
        "    listElim[A, lam(ys: List[A]) => List[B]](",
        "      vecnil[B](),",
        "      lam(x: A) => lam(tail: List[A]) => lam(ih: List[B]) =>",
        "        cons[B](f x, ih),",
        "      xs)",
        "  requireCompiled()",
        "",
        "export importedGenericListMap,",
        "  eponymCompiledRepr_importedGenericListMap,",
        "  importedGenericMapThen, eponymCompiledRepr_importedGenericMapThen,",
        "  importedGenericMapThenAgain,",
        "  eponymCompiledRepr_importedGenericMapThenAgain,",
        "  importedGenericMapThree,",
        "  eponymCompiledRepr_importedGenericMapThree,",
        "  importedGenericMapThreeAgain,",
        "  eponymCompiledRepr_importedGenericMapThreeAgain,",
        "  importedListChain, eponymCompiledRepr_importedListChain,",
        "  importedOptChain, eponymCompiledRepr_importedOptChain,",
        "  importedListOptChain, eponymCompiledRepr_importedListOptChain,",
        "  importedGenericChain, eponymCompiledRepr_importedGenericChain",
        "",
    ]
    # Keep generated helpers part of the ordinary Nim module API, alongside
    # their checked direct-representation exports.
    lines[-2:-2] = [
        "  importedGenericMapChain4, eponymCompiledRepr_importedGenericMapChain4,",
        "  importedGenericMapChain8, eponymCompiledRepr_importedGenericMapChain8,",
    ]
    return "\n".join(lines)


def imported_consumer_source() -> str:
    """Exercise typed and direct generic callback exports from another module."""
    lines = [
        "import std/[options, strutils]",
        "import imported_producer",
        "",
        'let pairs = @[(1, "one"), (2, "two")]',
        "let labels = proc(x: (int, string)): string = x[1]",
        "doAssert importedGenericListMap[(int, string), string](labels, pairs) ==",
        '  @["one", "two"]',
        "doAssert eponymCompiledRepr_importedGenericListMap[(int, string), string](",
        "  labels, pairs) == @[\"one\", \"two\"]",
        "let increment = proc(x: int): int = x + 1",
        "let double = proc(x: int): int = x * 2",
        "let render = proc(x: int): string = \"value:\" & $x",
        "let parseValue = proc(x: string): int = parseInt(x[6 .. ^1])",
        "doAssert importedGenericMapThree[int, string, int, int](render, parseValue, increment, @[10, 20]) == @[11, 21]",
        "doAssert eponymCompiledRepr_importedGenericMapThree[int, string, int, int](render, parseValue, increment, @[10, 20]) == @[11, 21]",
        "doAssert importedGenericMapThreeAgain[int, string, int, int](render, parseValue, increment, @[10, 20]) == @[11, 21]",
        "doAssert eponymCompiledRepr_importedGenericMapThreeAgain[int, string, int, int](render, parseValue, increment, @[10, 20]) == @[11, 21]",
        "doAssert importedGenericMapThen[int, string, int](render, parseValue, @[10, 20]) == @[10, 20]",
        "doAssert eponymCompiledRepr_importedGenericMapThen[int, string, int](render, parseValue, @[10, 20]) == @[10, 20]",
        "var appValues: seq[int] = @[]",
        "for i in 0 ..< 4096: appValues.add(i)",
        "for call in 0 .. 7:",
        "  var mapped: seq[int]",
        "  case call",
        "  of 0: mapped = importedGenericMapThen[int, int, int](increment, double, appValues)",
        "  of 1: mapped = eponymCompiledRepr_importedGenericMapThen[int, int, int](increment, double, appValues)",
        "  of 2: mapped = importedGenericMapThenAgain[int, int, int](increment, double, appValues)",
        "  of 3: mapped = eponymCompiledRepr_importedGenericMapThenAgain[int, int, int](increment, double, appValues)",
        "  of 4: mapped = importedGenericMapThree[int, int, int, int](increment, double, increment, appValues)",
        "  of 5: mapped = eponymCompiledRepr_importedGenericMapThree[int, int, int, int](increment, double, increment, appValues)",
        "  of 6: mapped = importedGenericMapThreeAgain[int, int, int, int](increment, double, increment, appValues)",
        "  else: mapped = eponymCompiledRepr_importedGenericMapThreeAgain[int, int, int, int](increment, double, increment, appValues)",
        "  if call < 4:",
        "    doAssert mapped.len == 4096 and mapped[0] == 2 and mapped[^1] == 8192",
        "  else:",
        "    doAssert mapped.len == 4096 and mapped[0] == 3 and mapped[^1] == 8193",
        "  var mappedTotal = 0",
        "  for value in mapped: mappedTotal += value",
        "  doAssert mappedTotal == (if call < 4: 16_781_312 else: 16_785_408)",
    ]
    lines += [
        "let incrementForChain = proc(x: int): int = x + 1",
    ]
    for depth in (4, 8):
        generic_types = ", ".join(["int"] * (depth + 1))
        callbacks = ", ".join(["incrementForChain"] * depth + ["@[1, 10]"])
        expected = f"@[{1 + depth}, {10 + depth}]"
        for direct in (False, True):
            call = ("eponymCompiledRepr_importedGenericMapChain"
                    if direct else "importedGenericMapChain") + str(depth)
            lines.append(
                f"doAssert {call}[{generic_types}]({callbacks}) == {expected}")
    lines += [
        "doAssert importedGenericMapChain4[int, string, int, string, int](",
        "  render, parseValue, render, parseValue, @[10, 20]) == @[10, 20]",
        "doAssert eponymCompiledRepr_importedGenericMapChain4[",
        "  int, string, int, string, int](render, parseValue, render,",
        "  parseValue, @[10, 20]) == @[10, 20]",
    ]
    lines += [
        "doAssert importedListChain(@[1, 2]) == 4",
        "doAssert eponymCompiledRepr_importedListChain(@[1, 2]) == 4",
        "doAssert importedOptChain(some(5)) == some(6)",
        "doAssert importedOptChain(none(int)) == none(int)",
        "doAssert eponymCompiledRepr_importedOptChain(some(5)) == some(6)",
        "doAssert importedListOptChain(@[some(5), none(int)])"
        " == @[5, 0, 5, 0]",
        "doAssert eponymCompiledRepr_importedListOptChain("
        "@[some(5), none(int)]) == @[5, 0, 5, 0]",
        "let bump = proc(x: int): int = x + 1",
        "doAssert importedGenericChain[int](bump, @[1, 2]) == @[2, 3, 1, 2]",
        "doAssert eponymCompiledRepr_importedGenericChain[int](bump, @[1, 2])"
        " == @[2, 3, 1, 2]",
        "# Chain producer exports across modules in the consumer.",
        "doAssert importedListChain("
        "importedGenericChain[int](bump, @[1])) == 4",
        "for attempt in 0 .. 3:",
        "  var rejected = false",
        "  try:",
        "    case attempt",
        "    of 0: discard importedListChain(@[-1])",
        "    of 1: discard eponymCompiledRepr_importedListChain(@[-1])",
        "    of 2: discard importedOptChain(some(-1))",
        "    else: discard importedListOptChain(@[some(-1)])",
        "  except ValueError:",
        "    rejected = true",
        '  doAssert rejected, "imported list/option chain rejection " & $attempt',
        'echo "imported generic callback boundaries passed"',
        "",
    ]
    return "\n".join(lines)


def imported_map_shape_source(ty: Ty) -> str:
    """Exercise an imported generic List map at one selected element shape."""
    elem = ty.args[0]
    lines = [
        "import std/[options, strutils]",
        "import imported_producer",
        "",
        "when isMainModule:",
    ]
    for direct in (False, True):
        boundary = "direct" if direct else "typed"
        host_type = elem.nim_type(direct)
        item = elem.valid(direct)
        call = ("eponymCompiledRepr_importedGenericListMap"
                if direct else "importedGenericListMap")
        lines += [
            f"  # seed={SEED} A={elem.eponym()} boundary={boundary} context=imported-generic-map",
            f"  let imported_{boundary}_values: seq[{host_type}] = @[{item}]",
            f"  let imported_{boundary}_callback: proc(x: {host_type}): {host_type} {{.closure.}} = proc(x: {host_type}): {host_type} = x",
            f"  doAssert {call}[{host_type}, {host_type}](imported_{boundary}_callback, imported_{boundary}_values) == imported_{boundary}_values",
            f"  let imported_{boundary}_result_callback: proc(x: {host_type}): Option[int] {{.closure.}} = proc(x: {host_type}): Option[int] = some(1)",
            f"  doAssert {call}[{host_type}, Option[int]](imported_{boundary}_result_callback, imported_{boundary}_values) == @[some(1)]",
            f"  var imported_{boundary}_bad_result_rejected = false",
            "  try:",
            f"    discard {call}[{host_type}, Option[int]](proc(x: {host_type}): Option[int] = some(-1), imported_{boundary}_values)",
            "  except ValueError as err:",
            f'    imported_{boundary}_bad_result_rejected = "negative" in err.msg',
            f'  doAssert imported_{boundary}_bad_result_rejected, "imported generic callback result needs an explicit Option[Nat] witness: {boundary} A={elem.eponym()}"',
        ]
    lines.append(
        f'  echo "imported generic List.map passed: seed={SEED}, A={elem.eponym()}, valid/invalid-callback-result=Option[Nat], typed/direct"')
    return "\n".join(lines) + "\n"


CROSS_SPECIMENS = [
    Ty("Nat"),
    Ty("Bool"),
    Ty("List", (Ty("Nat"),)),
    Ty("Option", (Ty("Bool"),)),
    Ty("Sigma", (Ty("Nat"), Ty("Bool"))),
    Ty("List", (Ty("Option", (Ty("Nat"),)),)),
    Ty("Option", (Ty("List", (Ty("Bool"),)),)),
    Ty("Sigma", (Ty("List", (Ty("Nat"),)), Ty("Option", (Ty("Bool"),)))),
]
CROSS_OPERATIONS = (
    "identity", "construction", "projection", "fold", "callback",
    "helper-chain",
)
CROSS_CONTEXTS = ("plain", "nested-container", "sigma", "record-field")


def cross_product_source(chunk: list[tuple[int, Ty]]) -> str:
    """Cross operations x contexts over fixed specimen shapes.

    For every specimen: identity, construction (Option/List/Sigma/
    record/nested), projection (Option/Sigma/record/nested head),
    List fold, callback application, and a helper chain composing
    construction with projection -- each called at the typed and the
    direct boundary, with invalid-leaf rejection in every context.
    Specimens are chunked two per module to bound macro work.
    """
    lines = [
        "import std/options",
        "import eponym_mac",
        "",
    ]
    for i, ty in chunk:
        lines += [
            f"type GenHost{i} = object",
            "  tag: int",
            f"  payload: {ty.nim_type(direct=True)}",
            "",
        ]
    lines += [
        "eponymBlock:",
        '  import "../../lib/nat.ep"',
        '  import "../../lib/bool.ep"',
        '  import "../../lib/list.ep"',
        '  import "../../lib/option.ep"',
        "  runtimeType(Nat, int)",
        "  runtimeType(Bool, int)",
        "  runtimeList(List)",
        "  runtimeOption(Option)",
    ]
    for i, ty in chunk:
        s = ty.eponym()
        opt_s = Ty("Option", (ty,))
        list_s = Ty("List", (ty,))
        nested = Ty("List", (opt_s,))
        lines += [
            f"  record(GenRec{i}):",
            "    field(tag, Nat)",
            f"    field(payload, {s})",
            f"  runtimeType(GenRec{i}, GenHost{i})",
            f"  proc crossId{i}(x: {s}): {s} = x",
            f"  proc crossMkOpt{i}(x: {s}): Option[{s}] = some[{s}](x)",
            f"  proc crossFromOpt{i}(o: Option[{s}], d: {s}): {s} =",
            f"    optionElim[{s}, lam(v: Option[{s}]) => {s}]"
            f"(d, lam(v: {s}) => v, o)",
            f"  proc crossEmpty{i}(): List[{s}] = nil",
            f"  proc crossMkList{i}(x: {s}): List[{s}] =",
            f"    cons[{s}](x, crossEmpty{i}())",
            f"  proc crossFold{i}(xs: List[{s}]): Nat =",
            f"    length {ty.type_argument()} xs",
            f"  proc crossApply{i}(f: Pi(x: {s}, {s}), x: {s}): {s} = f x",
            f"  proc crossChain{i}(x: {s}): {s} =",
            f"    crossFromOpt{i} (crossMkOpt{i} (crossId{i} x)) x",
            f"  proc crossEmptyNested{i}(): {nested.eponym()} = nil",
            f"  proc crossNestedMk{i}(x: {s}): {nested.eponym()} =",
            f"    cons[{opt_s.eponym()}](some[{s}](x), crossEmptyNested{i}())",
            f"  proc crossNestedId{i}(v: {nested.eponym()}): "
            f"{nested.eponym()} = v",
            f"  proc crossNestedProj{i}(v: {nested.eponym()}, d: {s}): {s} =",
            f"    listElim {opt_s.type_argument()} "
            f"(lam(u: {nested.eponym()}) => {s}) d "
            f"(lam(h: {opt_s.eponym()}) => lam(t: {nested.eponym()}) => "
            f"lam(ih: {s}) => optionElim[{s}, lam(v: Option[{s}]) => {s}]"
            f"(d, lam(v: {s}) => v, h)) v",
            f"  proc crossMkSigma{i}(x: {s}): Sig({s}, Nat) = "
            f"(x, suc (suc zero))",
            f"  proc crossSigmaProj{i}(p: Sig({s}, Nat)): {s} = fst p",
            f"  proc crossSigmaSwap{i}(p: Sig({s}, Nat)): Sig(Nat, {s}) = "
            f"(snd p, fst p)",
            f"  proc crossMkRec{i}(x: {s}): GenRec{i} = "
            f"mkGenRec{i}(suc (suc zero), x)",
            f"  proc crossRecProj{i}(r: GenRec{i}): {s} = r.payload",
            f"  proc crossRecId{i}(r: GenRec{i}): GenRec{i} = r",
        ]
    lines += ["  requireCompiled()", "", "when isMainModule:"]
    reject_counter = 0

    def reject(call: str, label: str) -> None:
        nonlocal reject_counter
        reject_counter += 1
        lines.extend([
            "  block:",
            "    var rejected = false",
            f"    try: discard {call}",
            "    except ValueError: rejected = true",
            f"    doAssert rejected, \"{label}\"",
        ])

    for i, ty in chunk:
        for direct in (False, True):
            boundary = "direct" if direct else "typed"
            prefix = "eponymCompiledRepr_" if direct else ""
            valid = ty.valid(direct)
            valid_direct = ty.valid(direct=True)
            host = ty.nim_type(direct)
            tag = (f"seed={SEED} specimen={ty.eponym()} "
                   f"boundary={boundary}")
            lines += [
                f"  # {tag} operations={','.join(CROSS_OPERATIONS)} "
                f"contexts={','.join(CROSS_CONTEXTS)}",
                f"  doAssert {prefix}crossId{i}({valid}) == {valid}",
                f"  doAssert {prefix}crossMkOpt{i}({valid}) == some({valid})",
                f"  doAssert {prefix}crossFromOpt{i}(some({valid}), {valid})"
                f" == {valid}",
                f"  doAssert {prefix}crossFromOpt{i}(none[{host}](), {valid})"
                f" == {valid}",
                f"  doAssert {prefix}crossMkList{i}({valid}) == @[{valid}]",
                f"  doAssert {prefix}crossFold{i}(@[{valid}, {valid}]) == 2",
                f"  doAssert {prefix}crossApply{i}("
                f"proc(x: {host}): {host} = x, {valid}) == {valid}",
                f"  doAssert {prefix}crossChain{i}({valid}) == {valid}",
                f"  doAssert {prefix}crossNestedMk{i}({valid})"
                f" == @[some({valid})]",
                f"  doAssert {prefix}crossNestedId{i}(@[some({valid})])"
                f" == @[some({valid})]",
                f"  doAssert {prefix}crossNestedProj{i}(@[some({valid})],"
                f" {valid}) == {valid}",
                f"  doAssert {prefix}crossMkSigma{i}({valid}) == ({valid}, 2)",
                f"  doAssert {prefix}crossSigmaProj{i}(({valid}, 2))"
                f" == {valid}",
                f"  doAssert {prefix}crossSigmaSwap{i}(({valid}, 2))"
                f" == (2, {valid})",
                f"  doAssert {prefix}crossMkRec{i}({valid}) == "
                f"GenHost{i}(tag: 2, payload: {valid_direct})",
                f"  doAssert {prefix}crossRecProj{i}("
                f"GenHost{i}(tag: 2, payload: {valid_direct})) == {valid}",
                f"  doAssert {prefix}crossRecId{i}("
                f"GenHost{i}(tag: 2, payload: {valid_direct})) == "
                f"GenHost{i}(tag: 2, payload: {valid_direct})",
            ]
            for leaf in ("Nat", "Bool"):
                if not ty.has(leaf):
                    continue
                if leaf == "Bool" and not direct:
                    continue
                bad = ty.invalid(leaf, direct)
                bad_direct = ty.invalid(leaf, True)
                reject(f"{prefix}crossId{i}({bad})",
                       f"{tag} context=plain invalid={leaf}")
                reject(f"{prefix}crossNestedId{i}(@[some({bad})])",
                       f"{tag} context=nested-container invalid={leaf}")
                reject(f"{prefix}crossSigmaProj{i}(({bad}, 2))",
                       f"{tag} context=sigma invalid={leaf}")
                reject(f"{prefix}crossRecProj{i}("
                       f"GenHost{i}(tag: 2, payload: {bad_direct}))",
                       f"{tag} context=record-field invalid={leaf}")
                reject(f"{prefix}crossApply{i}("
                       f"proc(x: {host}): {host} = {bad}, {valid})",
                       f"{tag} operation=callback invalid=result-{leaf}")
    lines += [
        '  echo "cross-product specimens passed: '
        + ", ".join(ty.eponym() for _, ty in chunk) + '"',
        "",
    ]
    return "\n".join(lines)


def imported_vec_producer_source() -> str:
    """Producer exporting composed Vec/Option helper chains."""
    return "\n".join([
        "import std/options",
        "import eponym_mac",
        "",
        "eponymBlock:",
        '  import "../../lib/nat.ep"',
        '  import "../../lib/bool.ep"',
        '  import "../../lib/option.ep"',
        '  import "../../lib/vec.ep"',
        "  runtimeType(Nat, int)",
        "  runtimeType(Bool, int)",
        "  runtimeOption(Option)",
        "  runtimeVector(Vec)",
        "  proc importedVecChain(n: Nat, xs: Vec[Nat, n]): "
        "Vec[Nat, add(n, n)] =",
        "    vappend (vmap (lam(x: Nat) => suc x) xs) xs",
        "  proc importedVecBoolChain(n: Nat, xs: Vec[Bool, n]): "
        "Vec[Bool, n] =",
        "    vmap (lam(b: Bool) => boolElim (lam(v: Bool) => Bool) "
        "false true b) (vmap (lam(b: Bool) => "
        "boolElim (lam(v: Bool) => Bool) false true b) xs)",
        "  proc importedVecFoldChain(n: Nat, xs: Vec[Nat, n]): Nat =",
        "    vecElim[Nat, lam(i: Nat) => lam(ys: Vec[Nat, i]) => Nat](zero,",
        "      lam(i: Nat) => lam(y: Nat) => lam(t: Vec[Nat, i]) =>",
        "        lam(ih: Nat) => add y ih, n, "
        "vmap (lam(x: Nat) => suc x) xs)",
        "  proc importedVecOptChain(n: Nat, xs: Vec[Option[Nat], n]): "
        "Vec[Nat, n] =",
        "    vmap (lam(o: Option[Nat]) => "
        "optionElim[Nat, lam(v: Option[Nat]) => Nat]"
        "(zero, lam(v: Nat) => v, o)) xs",
        "  requireCompiled()",
        "",
        "export importedVecChain, eponymCompiledRepr_importedVecChain,",
        "  importedVecBoolChain, eponymCompiledRepr_importedVecBoolChain,",
        "  importedVecFoldChain, eponymCompiledRepr_importedVecFoldChain,",
        "  importedVecOptChain, eponymCompiledRepr_importedVecOptChain",
        "",
    ])


def imported_vec_consumer_source() -> str:
    return "\n".join([
        "import std/options",
        "import imported_vec_producer",
        "",
        "doAssert importedVecChain(2, @[1, 2]) == @[2, 3, 1, 2]",
        "doAssert eponymCompiledRepr_importedVecChain(2, @[1, 2])"
        " == @[2, 3, 1, 2]",
        "doAssert importedVecBoolChain(2, @[true, false])"
        " == @[true, false]",
        "doAssert eponymCompiledRepr_importedVecBoolChain(2, @[1, 0])"
        " == @[1, 0]",
        "doAssert importedVecFoldChain(3, @[1, 2, 3]) == 9",
        "doAssert eponymCompiledRepr_importedVecFoldChain(3, @[1, 2, 3])"
        " == 9",
        "doAssert importedVecOptChain(2, @[some(5), none(int)]) == @[5, 0]",
        "doAssert eponymCompiledRepr_importedVecOptChain(2, "
        "@[some(5), none(int)]) == @[5, 0]",
        "for attempt in 0 .. 3:",
        "  var rejected = false",
        "  try:",
        "    case attempt",
        "    of 0: discard importedVecChain(3, @[1, 2])",
        "    of 1: discard eponymCompiledRepr_importedVecChain(3, @[1, 2])",
        "    of 2: discard eponymCompiledRepr_importedVecBoolChain(2, @[2, 0])",
        "    else: discard importedVecOptChain(2, @[some(-1), none(int)])",
        "  except ValueError:",
        "    rejected = true",
        '  doAssert rejected, "imported vec chain rejection " & $attempt',
        'echo "imported vec/option helper chains passed"',
        "",
    ])


def dependent_source() -> str:
    """Vec/record/dependent-callable shapes landed after the base grammar.

    Crosses runtime-length and static Vec, dependent Sigma, a dependent
    record, a dependent callable result, helper-calling-helper, a checked
    closure return (invalid host argument rejected), and an accumulator-
    changing vecElim fold, at typed and direct boundaries with wrong-length
    and noncanonical rejection.  List is absent: list.ep + vec.ep in one
    block is the qualified-import collision (#898), covered separately.
    """
    return "\n".join([
        "import std/options",
        "import eponym_mac",
        "",
        "type Sized = object",
        "  length: int",
        "  values: seq[int]",
        "",
        "eponymBlock:",
        '  import "../../lib/nat.ep"',
        '  import "../../lib/bool.ep"',
        '  import "../../lib/option.ep"',
        '  import "../../lib/vec.ep"',
        "  runtimeType(Nat, int)",
        "  runtimeType(Bool, int)",
        "  runtimeOption(Option)",
        "  runtimeVector(Vec)",
        "  record(SizedRec):",
        "    field(length, Nat)",
        "    field(values, Vec[Nat, length])",
        "  runtimeType(SizedRec, Sized)",
        "  proc vecPair(n: Nat, xs: Vec[Nat, n]): Sig(Nat, Vec[Nat, n]) = (n, xs)",
        "  proc staticVec(xs: Vec[Bool, 2]): Vec[Bool, 2] = xs",
        "  proc depSigma(s: Sig(n: Nat, Vec[Nat, n])): Nat = fst s",
        "  proc recLen(r: SizedRec): Nat = r.length",
        "  proc makeRec(n: Nat, xs: Vec[Nat, n]): SizedRec = mkSizedRec(n, xs)",
        "  proc applyMake(f: Pi(n: Nat, Vec[Nat, n])): Nat =",
        "    vecElim[Nat, lam(i: Nat) => lam(ys: Vec[Nat, i]) => Nat](zero,",
        "      lam(i: Nat) => lam(y: Nat) => lam(t: Vec[Nat, i]) =>",
        "        lam(ih: Nat) => add y ih, 3, f 3)",
        "  proc helper1(n: Nat): Nat = suc n",
        "  proc helper2(n: Nat): Nat = helper1 (helper1 n)",
        "  proc makeAdder(n: Nat): Pi(x: Nat, Nat) = lam(x: Nat) => add x n",
        "  proc foldWeighted(n: Nat, xs: Vec[Nat, n]): Nat =",
        "    vecElim[Nat, lam(i: Nat) => lam(ys: Vec[Nat, i]) => Nat](zero,",
        "      lam(i: Nat) => lam(x: Nat) => lam(tail: Vec[Nat, i]) =>",
        "        lam(ih: Nat) => add x (add ih ih), n, xs)",
        "  proc sigmaSwap(s: Sig(Nat, Bool)): Sig(Bool, Nat) = (snd s, fst s)",
        "  proc optOr(o: Option[Nat], d: Nat): Nat =",
        "    optionElim[Nat, lam(x: Option[Nat]) => Nat](d, lam(v: Nat) => v, o)",
        "  requireCompiled()",
        "",
        "when isMainModule:",
        "  doAssert vecPair(2, @[1, 2]) == (2, @[1, 2])",
        "  doAssert eponymCompiledRepr_vecPair(2, @[1, 2]) == (2, @[1, 2])",
        "  doAssert staticVec([true, false]) == [true, false]",
        "  doAssert eponymCompiledRepr_staticVec([1, 0]) == [1, 0]",
        "  doAssert depSigma((2, @[1, 2])) == 2",
        "  doAssert eponymCompiledRepr_depSigma((2, @[1, 2])) == 2",
        "  doAssert recLen(Sized(length: 2, values: @[1, 2])) == 2",
        "  doAssert eponymCompiledRepr_recLen(Sized(length: 2, values: @[1, 2])) == 2",
        "  doAssert makeRec(2, @[1, 2]) == Sized(length: 2, values: @[1, 2])",
        "  doAssert applyMake(proc(n: int): seq[int] = @[1, 2, 3]) == 6",
        "  doAssert eponymCompiledRepr_applyMake(proc(n: int): seq[int] = @[1, 2, 3]) == 6",
        "  doAssert helper2(1) == 3",
        "  doAssert eponymCompiledRepr_helper2(1) == 3",
        "  let adder = makeAdder(4)",
        "  doAssert adder(3) == 7",
        "  doAssert foldWeighted(3, @[1, 2, 3]) == 17",
        "  doAssert eponymCompiledRepr_foldWeighted(3, @[1, 2, 3]) == 17",
        "  doAssert sigmaSwap((3, true)) == (true, 3)",
        "  doAssert eponymCompiledRepr_sigmaSwap((3, 1)) == (1, 3)",
        "  doAssert optOr(some(5), 9) == 5",
        "  doAssert optOr(none(int), 9) == 9",
        "  var mutated = @[1, 2]",
        "  discard vecPair(2, mutated)",
        "  mutated[0] = -1",
        "  for attempt in 0 .. 9:",
        "    var rejected = false",
        "    try:",
        "      case attempt",
        "      of 0: discard vecPair(3, @[1, 2])",
        "      of 1: discard eponymCompiledRepr_vecPair(3, @[1, 2])",
        "      of 2: discard eponymCompiledRepr_staticVec([2, 0])",
        "      of 3: discard depSigma((3, @[1, 2]))",
        "      of 4: discard eponymCompiledRepr_depSigma((3, @[1, 2]))",
        "      of 5: discard recLen(Sized(length: 3, values: @[1, 2]))",
        "      of 6: discard eponymCompiledRepr_recLen(Sized(length: 3, values: @[1, 2]))",
        "      of 7: discard applyMake(proc(n: int): seq[int] = @[1])",
        "      of 8: discard adder(-1)",
        "      else: discard vecPair(2, mutated)",
        "    except ValueError:",
        "      rejected = true",
        "    doAssert rejected, \"dependent closure rejection attempt \" & $attempt",
        '  echo "dependent closure shapes passed"',
        "",
    ])


def indexed_fixture_source() -> str:
    """Indexed family with container and higher-order occurrences."""
    return "\n".join([
        'import "../../lib/nat.ep"',
        'import "../../lib/option.ep"',
        "data(Fam, Nat -> Univ) where",
        "| famEmpty : Fam zero",
        "| famNode (n : Nat) (x : Nat) (child : Fam n) : Fam (suc n)",
        "| famOpt (n : Nat) (o : Option[Fam[n]]) : Fam n",
        "| famFun (n : Nat) (k : Nat -> Fam n) : Fam n",
        "",
    ])


def indexed_source() -> str:
    """Construction/transport of an indexed family; wrong index rejects.

    The direct entry drops the static index binder, so direct wrong-index
    evidence is the typed entry plus the eliminator-computed index shape
    in the dependent module; node payload validation runs at both.
    """
    return "\n".join([
        "import std/options",
        "import eponym_mac",
        "",
        "eponymBlock:",
        '  import "../../lib/nat.ep"',
        '  import "../../lib/option.ep"',
        '  import "generated_fam.ep"',
        "  runtimeType(Nat, int)",
        "  runtimeOption(Option)",
        "  runtimeIndexedFamily(Fam)",
        "  proc mkEmpty(): Fam[zero] = famEmpty",
        "  proc mkNode(n: Nat, x: Nat, c: Fam[n]): Fam[suc(n)] = famNode(n, x, c)",
        "  proc mkOpt(n: Nat, o: Option[Fam[n]]): Fam[n] = famOpt(n, o)",
"  proc mkFun(n: Nat, k: Nat -> Fam[n]): Fam[n] = famFun(n, k)",
        "  proc passFam(n: Nat, c: Fam[n]): Fam[n] = c",
        "  proc passElimFam(n: Nat, c: Fam (natElim[lam(k: Nat) => Nat](",
        "      suc zero, lam(k: Nat) => lam(ih: Nat) => suc ih, n))): Nat = n",
        "  requireCompiled()",
        "",
        "when isMainModule:",
        "  let node = mkNode(0, 7, mkEmpty())",
        "  discard passFam(1, node)",
        "  discard eponymCompiledRepr_passFam(node)",
        "  discard passFam(1, mkOpt(1, some(node)))",
        "  discard passFam(1, mkFun(1, proc(k: int): typeof(node) = node))",
        "  doAssert passElimFam(0, node) == 0",
        "  for attempt in 0 .. 2:",
        "    var rejected = false",
        "    try:",
        "      case attempt",
        "      of 0: discard passFam(2, node)",
        "      of 1: discard passFam(2, mkOpt(2, some(node)))",
        "      else: discard passElimFam(1, node)",
        "    except ValueError:",
        "      rejected = true",
        "    doAssert rejected, \"indexed closure rejection attempt \" & $attempt",
        '  echo "indexed closure shapes passed"',
        "",
    ])


def rejected_source() -> str:
    """Known rejected form: array Vec into a seq callback (no O(n) copy)."""
    return "\n".join([
        "import eponym_mac",
        "",
        "eponymBlock:",
        '  import "../../lib/nat.ep"',
        '  import "../../lib/vec.ep"',
        "  runtimeType(Nat, int)",
        "  runtimeVector(Vec)",
        "  proc applyArr(f: Pi(xs: Vec[Nat, 2], Nat), xs: Vec[Nat, 2]): Nat =",
        "    f xs",
        "  requireCompiled()",
        "",
    ])


# Evaluator/Value-backend symbols that must not appear in the generated
# main-module C of a strict fixture.  Macro-time checker machinery lives
# in other translation units and is excluded by construction.
FORBIDDEN_STRICT_SYMBOLS = (
    "evalWithBindings", "evalWhnf", "tyObject_Value__", "runtimeValue",
)


def run_generated(nim: str, work: Path, name: str, source: str) -> int:
    path = work / f"{name}.nim"
    path.write_text(source)
    command = [
        nim, "c", "-r", "--hints:off", "--path:src", "--path:src/eponym",
        f"--nimcache:{work / (name + '-nimcache')}", str(path),
    ]
    result = subprocess.run(command, cwd=ROOT, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.stdout:
        print(result.stdout, end="")
    if result.returncode:
        print(f"generated fixture: {path}")
    return result.returncode


def main() -> int:
    cases = selected_types()
    nim = shutil.which("nim")
    if not nim:
        raise SystemExit("nim is required on PATH")
    print(f"runtime closure seed={SEED}; depth<={MAX_DEPTH}; cases:",
          ", ".join(ty.eponym() for ty in cases))
    with tempfile.TemporaryDirectory(prefix=".runtime-closure-", dir=ROOT / "tests") as temp:
        work = Path(temp)
        source = work / "generated_transport.nim"
        source.write_text(nim_source(cases))
        command = [
            nim, "c", "-r", "--hints:off", "--path:src", "--path:src/eponym",
            f"--nimcache:{work / 'nimcache'}", str(source),
        ]
        result = subprocess.run(command, cwd=ROOT, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.stdout:
            print(result.stdout, end="")
        if result.returncode:
            print(f"generated fixture: {source}")
            return result.returncode

        for index, ty in enumerate(cases):
            if ty.form != "List":
                continue
            map_source = work / f"generated_map_option_nat_{index}.nim"
            map_source.write_text(map_result_source(ty))
            map_command = [
                nim, "c", "-r", "--hints:off", "--path:src", "--path:src/eponym",
                f"--nimcache:{work / f'map-option-nat-nimcache-{index}'}",
                str(map_source),
            ]
            map_result = subprocess.run(
                map_command, cwd=ROOT, text=True,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if map_result.stdout:
                print(map_result.stdout, end="")
            if map_result.returncode:
                print(f"generated alternate-result map fixture: {map_source}")
                return map_result.returncode

        for index, ty in enumerate(cases):
            if ty.form != "List":
                continue
            length_source = work / f"generated_list_length_{index}.nim"
            length_source.write_text(list_length_source(ty))
            length_command = [
                nim, "c", "-r", "--hints:off", "--path:src", "--path:src/eponym",
                f"--nimcache:{work / f'list-length-nimcache-{index}'}",
                str(length_source),
            ]
            length_result = subprocess.run(
                length_command, cwd=ROOT, text=True,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if length_result.stdout:
                print(length_result.stdout, end="")
            if length_result.returncode:
                print(f"generated List length fixture: {length_source}")
                return length_result.returncode

        producer = work / "imported_producer.nim"
        consumer = work / "imported_consumer.nim"
        producer.write_text(imported_producer_source())
        consumer.write_text(imported_consumer_source())
        imported_command = [
            nim, "c", "-r", "--hints:off", "--path:src", "--path:src/eponym",
            f"--nimcache:{work / 'imported-nimcache'}", str(consumer),
        ]
        imported_result = subprocess.run(
            imported_command, cwd=ROOT, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if imported_result.stdout:
            print(imported_result.stdout, end="")
        if imported_result.returncode:
            print(f"generated imported fixture: {producer}, {consumer}")
            return imported_result.returncode

        # Cross an imported generic helper with the selected depth-0–3 List
        # element shapes. Separate consumers bound generic compile-time work.
        for index, ty in enumerate(cases):
            if ty.form != "List":
                continue
            shape_rc = run_generated(
                nim, work, f"imported_map_shape_{index}",
                imported_map_shape_source(ty))
            if shape_rc:
                return shape_rc

        # Shape-by-operation/context cross-product over specimen shapes,
        # two specimens per module to bound macro work.
        specimens = list(enumerate(CROSS_SPECIMENS))
        for chunk_start in range(0, len(specimens), 2):
            chunk = specimens[chunk_start:chunk_start + 2]
            cross_rc = run_generated(
                nim, work, f"generated_cross_{chunk_start // 2}",
                cross_product_source(chunk))
            if cross_rc:
                return cross_rc
        print("cross-product coverage: "
              f"{len(CROSS_SPECIMENS)} specimens x "
              f"{len(CROSS_OPERATIONS)} operations "
              f"({','.join(CROSS_OPERATIONS)}) x "
              f"{len(CROSS_CONTEXTS)} contexts "
              f"({','.join(CROSS_CONTEXTS)}) x typed/direct")

        (work / "imported_vec_producer.nim").write_text(
            imported_vec_producer_source())
        vec_rc = run_generated(nim, work, "imported_vec_consumer",
                               imported_vec_consumer_source())
        if vec_rc:
            return vec_rc

        # Shapes landed after the base grammar: dependent Vec/Sigma/record/
        # callable, helper chains, checked closures, accumulator folds.
        dep_rc = run_generated(nim, work, "generated_dependent",
                               dependent_source())
        if dep_rc:
            return dep_rc
        # Strict artifact check: no evaluator/Value fallback symbols in the
        # generated main-module C (macro-time checker units excluded).
        dep_cache = work / "generated_dependent-nimcache"
        main_c = sorted(dep_cache.glob("@mgenerated_dependent.nim.c"))
        if not main_c:
            print("strict artifact check: generated main C not found")
            return 1
        c_text = main_c[0].read_text(errors="replace")
        leaked = [sym for sym in FORBIDDEN_STRICT_SYMBOLS if sym in c_text]
        if leaked:
            print(f"strict artifact check: evaluator symbols leaked: {leaked}")
            return 1
        print("strict artifact check passed: no evaluator/Value symbols "
              "in generated main-module C")

        (work / "generated_fam.ep").write_text(indexed_fixture_source())
        idx_rc = run_generated(nim, work, "generated_indexed",
                               indexed_source())
        if idx_rc:
            return idx_rc

        # Known rejected form must fail with its specific diagnostic and
        # plan path, outside the promised subfragment.
        rej_path = work / "generated_rejected.nim"
        rej_path.write_text(rejected_source())
        rej = subprocess.run(
            [nim, "c", "--hints:off", "--path:src", "--path:src/eponym",
             f"--nimcache:{work / 'rejected-nimcache'}", str(rej_path)],
            cwd=ROOT, text=True, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT)
        if rej.returncode == 0:
            print("rejected-form fixture unexpectedly compiled")
            return 1
        for needle in ("no O(n) array/sequence conversion is inserted",
                       "[runtime path:"):
            if needle not in rej.stdout:
                print(rej.stdout)
                print(f"rejected-form diagnostic missing: {needle}")
                return 1
        print("rejected-form diagnostic check passed: array Vec into seq "
              "callback names the no-O(n)-conversion rule and plan path")
    print("closure coverage: base grammar depth<=3 identity/append/map/"
          "length/generic/imported + imported generic callback chains "
          "(2/3/4/8 stages;heterogeneous;4096-value pipeline) + cross-product specimens x operations "
          "x contexts x typed/direct + imported list/option/vec helper "
          "chains + dependent Vec/Sigma/record/callable/"
          "closure/fold + indexed family container/HO/eliminator-index + "
          "strict-artifact + rejected-form diagnostic")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
