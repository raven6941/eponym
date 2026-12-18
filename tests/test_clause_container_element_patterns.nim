## Clause recursion through nested container element patterns (#581
## Gate 3 remainder): a clause matching `tOpt(m, some(t))` or
## `tList(m, cons(t, ts))` recurses on the element `t` through the
## container field's package induction hypothesis
## (`Option`/`List` of `Sig(q: Tree m, C m q)`): the nested split
## scrutinizes the package IH instead of the field, the element
## variable denotes the package's first projection, and a recursive
## call on it rewrites to the second projection. Rest arguments,
## deeper element patterns, joint mutual defs, and standalone `.ep`
## defs compose; a wrong-index node produced inside the element
## rejects at the typed and direct boundaries.
import std/options
import eponym_mac
import eponym_embed

proc expectReject(name: string, f: proc()) =
  var rejected = false
  try:
    f()
  except ValueError:
    rejected = true
  doAssert rejected, name & " must be rejected"

eponymBlock:
  import "fixtures/clause_container_element_tree.ep"
  runtimeType(Nat, int)
  runtimeOption(Option)
  runtimeList(List)
  runtimeIndexedFamily(Tree)
  requireCompiled()
  def(csize, Pi({n: Nat}, Tree[n] -> Nat)):
    clause([tLeaf], suc(zero))
    clause([tFun(m, k)], suc(csize(k(zero))))
    clause([tOpt(m, some(t))], suc(csize(t)))
    clause([tOpt(m, none)], suc(zero))
    clause([tList(m, nil)], suc(zero))
    clause([tList(m, cons(t, nil))], suc(csize(t)))
    clause([tList(m, cons(t, cons(t2, ts)))],
      suc(add(add(csize(t), csize(t2)), length[Tree[m]](ts))))
  def(cdepth, Pi({n: Nat}, Tree[n] -> Nat -> Nat)):
    clause([tLeaf, acc], acc)
    clause([tFun(m, k), acc], cdepth(k(zero), suc(acc)))
    clause([tOpt(m, some(t)), acc], cdepth(t, suc(acc)))
    clause([tOpt(m, none), acc], acc)
    clause([tList(m, cons(t, ts)), acc], cdepth(t, suc(acc)))
    clause([tList(m, nil), acc], acc)
  def(chead, Pi({n: Nat}, Tree[n] -> Nat)):
    clause([tLeaf], suc(zero))
    clause([tFun(m, k)], suc(chead(k(zero))))
    clause([tOpt(m, some(tLeaf))], suc(suc(zero)))
    clause([tOpt(m, some(tFun(q, k)))], suc(suc(suc(zero))))
    clause([tOpt(m, some(t))], suc(zero))
    clause([tOpt(m, none)], suc(zero))
    clause([tList(m, xs)], suc(zero))
  proc mkLeaf(): Tree[zero] = tLeaf
  proc mkFun(n: Nat, k: Nat -> Tree[n]): Tree[suc(n)] = tFun(n, k)
  proc mkOpt(n: Nat, o: Option[Tree[n]]): Tree[n] = tOpt(n, o)
  proc mkList(n: Nat, xs: List[Tree[n]]): Tree[n] = tList(n, xs)

let leaf = mkLeaf()
let optLeaf = mkOpt(0, some(leaf))
let optOptLeaf = mkOpt(0, some(optLeaf))
doAssert csize(0, leaf) == 1
doAssert csize(0, optLeaf) == 2
doAssert csize(0, optOptLeaf) == 3
doAssert csize(0, mkOpt(0, none[typeof(leaf)]())) == 1
doAssert csize(0, mkList(0, @[leaf])) == 2
doAssert csize(0, mkList(0, @[leaf, optLeaf, leaf])) == 5
doAssert eponymCompiledRepr_csize(0, optOptLeaf) == 3
doAssert eponymCompiledRepr_csize(0, mkList(0, @[leaf, optLeaf, leaf])) == 5
doAssert cdepth(0, optOptLeaf, 10) == 12
doAssert cdepth(0, mkList(0, @[optLeaf]), 10) == 12
doAssert chead(0, optLeaf) == 2
doAssert chead(0, mkOpt(0, some(optLeaf))) == 1
doAssert chead(1, mkOpt(1, some(mkFun(0,
  proc(x: int): auto = leaf)))) == 3

# Wrong-index node produced inside the container element rejects
# through the package IH at typed and direct entries.
let badElem = mkFun(0, proc(x: int): auto =
  mkFun(0, proc(y: int): auto = leaf))
expectReject("wrong-index element (Option, typed)",
  proc() = discard csize(0, mkOpt(0, some(badElem))))
expectReject("wrong-index element (Option, direct)",
  proc() = discard eponymCompiledRepr_csize(0, mkOpt(0, some(badElem))))
expectReject("wrong-index element (List, typed)",
  proc() = discard csize(0, mkList(0, @[badElem])))
expectReject("wrong-index element (List, direct)",
  proc() = discard eponymCompiledRepr_csize(0, mkList(0, @[badElem])))

# Standalone `.ep` clause def with the same nested patterns.
eponymBlock:
  import "fixtures/clause_container_element.ep"
  runtimeType(Nat, int)
  runtimeOption(Option)
  runtimeList(List)
  runtimeIndexedFamily(Tree)
  requireCompiled()
  proc mkEpLeaf(): Tree[zero] = tLeaf
  proc mkEpOpt(n: Nat, o: Option[Tree[n]]): Tree[n] = tOpt(n, o)
  proc mkEpList(n: Nat, xs: List[Tree[n]]): Tree[n] = tList(n, xs)
  proc epSizeW(n: Nat, t: Tree[n]): Nat = epSize(t)

doAssert epSizeW(0, mkEpOpt(0, some(mkEpLeaf()))) == 2
doAssert epSizeW(0, mkEpList(0, @[mkEpLeaf(), mkEpLeaf()])) == 2
doAssert eponymCompiledRepr_epSizeW(0, mkEpOpt(0, some(mkEpLeaf()))) == 2

# Joint mutual clause defs recursing through container elements.
eponymBlock:
  import "fixtures/runtime_mutual_nested_containers.ep"
  runtimeType(Nat, int)
  runtimeOption(Option)
  runtimeList(List)
  runtimeIndexedFamilyGroup(Expr, Pattern)
  requireCompiled()
  mutual:
    def(exprSize, Pi({n: Nat}, Expr[n] -> Nat)):
      clause([eLeaf], suc(zero))
      clause([eOpt(m, some(p))], suc(patternSize(p)))
      clause([eOpt(m, none)], suc(zero))
      clause([eList(m, cons(p, ps))], suc(patternSize(p)))
      clause([eList(m, nil)], suc(zero))
      clause([eSig(s)], suc(patternSize(snd(s))))
      clause([eSigFirst(m, s)], suc(patternSize(fst(s))))
    def(patternSize, Pi({n: Nat}, Pattern[n] -> Nat)):
      clause([pLeaf], suc(zero))
      clause([pExpr(m, e)], suc(exprSize(e)))
      clause([pOpt(m, o)], suc(zero))
  proc mkPLeaf(): Pattern[zero] = pLeaf
  proc mkEOpt(n: Nat, o: Option[Pattern[n]]): Expr[n] = eOpt(n, o)
  proc mkEList(n: Nat, xs: List[Pattern[n]]): Expr[n] = eList(n, xs)

doAssert exprSize(0, mkEOpt(0, some(mkPLeaf()))) == 2
doAssert exprSize(0, mkEList(0, @[mkPLeaf()])) == 2
doAssert eponymCompiledRepr_exprSize(0, mkEOpt(0, some(mkPLeaf()))) == 2

echo "test_clause_container_element_patterns: ok"
