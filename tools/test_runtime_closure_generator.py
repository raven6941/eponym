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
        f'  echo "runtime closure generator passed: seed={SEED}, cases={len(cases)}, operations={len(list_cases)}xList.append+{len(list_cases)}xList.map(identity;invalid-result)+typed/direct+{sum(ty.form == "List" for ty in cases)}xList.map(Option[Nat])+{sum(ty.form == "List" for ty in cases)}xList.length+5xgeneric-List[A]-append+List[Option[Nat]].map(callback)+generic-identity+imported-generic-map(callback)"',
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
    return "\n".join([
        "import eponym_mac",
        "",
        "eponymBlock:",
        '  import "../../lib/nat.ep"',
        '  import "../../lib/bool.ep"',
        '  import "../../lib/list.ep"',
        "  runtimeType(Nat, int)",
        "  runtimeType(Bool, int)",
        "  runtimeList(List)",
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
        "  eponymCompiledRepr_importedGenericListMap",
        "",
    ])


def imported_consumer_source() -> str:
    """Exercise typed and direct generic callback exports from another module."""
    return "\n".join([
        "import imported_producer",
        "",
        'let pairs = @[(1, "one"), (2, "two")]',
        "let labels = proc(x: (int, string)): string = x[1]",
        "doAssert importedGenericListMap[(int, string), string](labels, pairs) ==",
        '  @["one", "two"]',
        "doAssert eponymCompiledRepr_importedGenericListMap[(int, string), string](",
        "  labels, pairs) == @[\"one\", \"two\"]",
        'echo "imported generic callback boundaries passed"',
        "",
    ])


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
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
