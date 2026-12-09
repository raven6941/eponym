import eponym_mac
import std/options

eponymBlock:
  import "../../lib/nat.ep"
  import "../../lib/bool.ep"
  import "../../lib/option.ep"
  import "../../lib/list.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, int)
  runtimeOption(Option)
  runtimeList(List)
  runtimeTypeWitness(Option[Sig(Nat, Bool)], Option[tuple[first: int, second: int]])
  runtimeTypeWitness(Option[Sig(Int, Bool)], Option[tuple[first: int, second: int]])
  proc genericListIdentity[A: Univ](values: List[A]): List[A] = values

discard eponymCompiledRepr_genericListIdentity[
  Option[tuple[first: int, second: int]]](@[some((1, 1))])
