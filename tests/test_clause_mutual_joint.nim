## Joint mutual clause compilation (#581 Gate 3 remainder): a
## `mutual` block with one clause def per member of a mutual data
## group compiles jointly through the group eliminator -- each
## member's motive is its def's clause motive, methods come from
## every member's clauses, and cross-family recursive calls rewrite
## to the target member's induction hypothesis (direct field,
## higher-order application `g (k a...)`, Sigma projection
## `g (snd s)`). A wrong-index node produced by a higher-order
## field rejects at the typed and direct boundaries, as through
## the eliminator form. A lone clause def over one member still
## rejects by name (pinned in test_embedded_error_path).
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

# Direct cross-family fields.
eponymBlock:
  import "fixtures/runtime_mutual_family_group.ep"
  runtimeType(Nat, int)
  runtimeIndexedFamilyGroup(Expr, Pattern)
  requireCompiled()
  mutual:
    def(exprSize, Pi({n: Nat}, Expr[n] -> Nat)):
      clause([eLeaf], suc(zero))
      clause([ePattern(m, p)], suc(patternSize(p)))
      clause([eValue(m, v)], suc(zero))
    def(patternSize, Pi({n: Nat}, Pattern[n] -> Nat)):
      clause([pExpr(m, e)], suc(exprSize(e)))
  proc mkLeaf(): Expr[zero] = eLeaf
  proc mkPat(n: Nat, e: Expr[n]): Pattern[n] = pExpr(n, e)
  proc mkWithPat(n: Nat, p: Pattern[n]): Expr[n] = ePattern(n, p)

doAssert exprSize(0, mkLeaf()) == 1
doAssert exprSize(0, mkWithPat(0, mkPat(0, mkLeaf()))) == 3
doAssert patternSize(0, mkPat(0, mkLeaf())) == 2
doAssert eponymCompiledRepr_exprSize(0,
  mkWithPat(0, mkPat(0, mkLeaf()))) == 3
doAssert eponymCompiledRepr_patternSize(0, mkPat(0, mkLeaf())) == 2

# Higher-order cross-family fields: recursive calls on `k a...`
# rewrite to the other member's IH.
eponymBlock:
  import "fixtures/runtime_mutual_ho_occurrences.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeIndexedFamilyGroup(Expr, Pattern)
  requireCompiled()
  mutual:
    def(hoExprSize, Pi({n: Nat}, Expr[n] -> Nat)):
      clause([eLeaf], suc(zero))
      clause([eFun(m, k)], suc(hoPatternSize(k(zero))))
      clause([eDep(k)], suc(hoPatternSize(k(zero))))
    def(hoPatternSize, Pi({n: Nat}, Pattern[n] -> Nat)):
      clause([pExpr(m, e)], suc(hoExprSize(e)))
  proc mkHoLeaf(): Expr[zero] = eLeaf
  proc mkHoPat(n: Nat, e: Expr[n]): Pattern[n] = pExpr(n, e)
  proc mkHoFun(n: Nat, k: Nat -> Pattern[n]): Expr[n] = eFun(n, k)
  proc mkHoDep(k: Pi(m: Nat, Pattern[m])): Expr[zero] = eDep(k)

let goodHo = mkHoFun(0, proc(x: int): auto = mkHoPat(0, mkHoLeaf()))
doAssert hoExprSize(0, goodHo) == 3
doAssert eponymCompiledRepr_hoExprSize(0, goodHo) == 3
doAssert hoExprSize(0, mkHoDep(proc(m: int): auto =
  mkHoPat(0, mkHoLeaf()))) == 3
doAssert hoPatternSize(0, mkHoPat(0, mkHoLeaf())) == 2

# Wrong-index produced node rejects through typed and direct entries.
let badHo = mkHoFun(0, proc(x: int): auto =
  mkHoPat(1, mkHoFun(1, proc(y: int): auto = mkHoPat(1, mkHoLeaf()))))
expectReject("wrong-index produced node (typed)",
  proc() = discard hoExprSize(0, badHo))
expectReject("wrong-index produced node (direct)",
  proc() = discard eponymCompiledRepr_hoExprSize(0, badHo))

# Container cross-family fields: Sigma projection recursion into
# the other member; Option/List fields take the package IH binder.
eponymBlock:
  import "fixtures/runtime_mutual_nested_containers.ep"
  runtimeType(Nat, int)
  runtimeOption(Option)
  runtimeList(List)
  runtimeIndexedFamilyGroup(Expr, Pattern)
  requireCompiled()
  mutual:
    def(cExprSize, Pi({n: Nat}, Expr[n] -> Nat)):
      clause([eLeaf], suc(zero))
      clause([eOpt(m, o)], suc(suc(zero)))
      clause([eList(m, xs)], suc(suc(zero)))
      clause([eSig(s)], suc(cPatternSize(snd(s))))
      clause([eSigFirst(m, s)], suc(cPatternSize(fst(s))))
    def(cPatternSize, Pi({n: Nat}, Pattern[n] -> Nat)):
      clause([pLeaf], suc(zero))
      clause([pExpr(m, e)], suc(cExprSize(e)))
      clause([pOpt(m, o)], suc(suc(zero)))
  proc mkCLeaf(): Expr[zero] = eLeaf
  proc mkCPatLeaf(): Pattern[zero] = pLeaf
  proc mkCPat(n: Nat, e: Expr[n]): Pattern[n] = pExpr(n, e)
  proc mkCSig(s: Sig(m: Nat, Pattern[m])): Expr[zero] = eSig(s)
  proc mkCSigFirst(n: Nat, s: Sig(p: Pattern[n], Nat)): Expr[n] =
    eSigFirst(n, s)
  proc mkCOpt(n: Nat, o: Option[Pattern[n]]): Expr[n] = eOpt(n, o)

doAssert cExprSize(0, mkCLeaf()) == 1
doAssert cExprSize(0, mkCSig((0, mkCPat(0, mkCLeaf())))) == 3
doAssert cExprSize(0, mkCSigFirst(0, (mkCPat(0, mkCLeaf()), 7))) == 3
doAssert cExprSize(0, mkCOpt(0, some(mkCPatLeaf()))) == 2
doAssert cPatternSize(0, mkCPatLeaf()) == 1
doAssert eponymCompiledRepr_cExprSize(0,
  mkCSig((0, mkCPat(0, mkCLeaf())))) == 3

# Parameterized group: both defs instantiate the shared Univ
# parameter identically.
eponymBlock:
  import "fixtures/runtime_mutual_ho_parameterized.ep"
  runtimeType(Nat, int)
  runtimeIndexedFamilyGroup(GA, GB)
  requireCompiled()
  mutual:
    def(gaSize, Pi({n: Nat}, GA[Nat, n] -> Nat)):
      clause([gaLeaf], suc(zero))
      clause([gaFun(m, x, k)], suc(gbSize(k(zero))))
    def(gbSize, Pi({n: Nat}, GB[Nat, n] -> Nat)):
      clause([gbA(m, a)], suc(gaSize(a)))
  proc mkGALeaf(): GA[Nat, zero] = gaLeaf[Nat]
  proc mkGAFun(x: Nat, k: Nat -> GB[Nat, zero]): GA[Nat, zero] =
    gaFun[Nat](zero, x, k)
  proc mkGB(n: Nat, a: GA[Nat, n]): GB[Nat, n] = gbA[Nat](n, a)

doAssert gaSize(0, mkGALeaf()) == 1
doAssert gaSize(0, mkGAFun(7, proc(x: int): auto =
  mkGB(0, mkGALeaf()))) == 3
doAssert gbSize(0, mkGB(0, mkGALeaf())) == 2

# Rest arguments thread through the joint motives: the IH takes
# the sibling def's rest telescope.
eponymBlock:
  import "fixtures/runtime_mutual_family_group.ep"
  runtimeType(Nat, int)
  runtimeIndexedFamilyGroup(Expr, Pattern)
  requireCompiled()
  mutual:
    def(exprDepth, Pi({n: Nat}, Expr[n] -> Nat -> Nat)):
      clause([eLeaf, acc], suc(acc))
      clause([ePattern(m, p), acc], patternDepth(p, suc(acc)))
      clause([eValue(m, v), acc], suc(acc))
    def(patternDepth, Pi({n: Nat}, Pattern[n] -> Nat -> Nat)):
      clause([pExpr(m, e), acc], exprDepth(e, suc(acc)))
  proc mkDLeaf(): Expr[zero] = eLeaf
  proc mkDPat(n: Nat, e: Expr[n]): Pattern[n] = pExpr(n, e)
  proc mkDWithPat(n: Nat, p: Pattern[n]): Expr[n] = ePattern(n, p)

doAssert exprDepth(0, mkDLeaf(), 10) == 11
doAssert exprDepth(0, mkDWithPat(0, mkDPat(0, mkDLeaf())), 10) == 13
doAssert patternDepth(0, mkDPat(0, mkDLeaf()), 10) == 12

# Index-dependent motives: each member's result mentions its
# own index.
eponymBlock:
  import "fixtures/runtime_mutual_family_group.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeVector(Vec)
  runtimeIndexedFamilyGroup(Expr, Pattern)
  requireCompiled()
  proc rep(k: Nat, x: Nat): Vec[Nat, k] = natElim (lam(i: Nat) => Vec Nat i) (vecnil[Nat]()) (lam(i: Nat) => lam(ih: Vec Nat i) => cons[Nat, i](x, ih)) k
  mutual:
    def(exprVec, Pi({n: Nat}, Expr[n] -> Vec[Nat, n])):
      clause([eLeaf], vecnil[Nat]())
      clause([ePattern(m, p)], patternVec(p))
      clause([eValue(m, v)], rep(m, v))
    def(patternVec, Pi({n: Nat}, Pattern[n] -> Vec[Nat, n])):
      clause([pExpr(m, e)], exprVec(e))
  proc mkVLeaf(): Expr[zero] = eLeaf
  proc mkVValue(n: Nat, v: Nat): Expr[n] = eValue(n, v)
  proc mkVPat(n: Nat, e: Expr[n]): Pattern[n] = pExpr(n, e)
  proc mkVWithPat(n: Nat, p: Pattern[n]): Expr[n] = ePattern(n, p)

doAssert exprVec(0, mkVLeaf()).len == 0
doAssert exprVec(2, mkVWithPat(2, mkVPat(2, mkVValue(2, 9)))) == @[9, 9]
doAssert patternVec(2, mkVPat(2, mkVValue(2, 9))) == @[9, 9]

# Standalone .ep joint defs, imported and run through the
# boundary.
eponymBlock:
  import "fixtures/clause_mutual_joint.ep"
  runtimeType(Nat, int)
  runtimeIndexedFamilyGroup(JExpr, JPattern)
  requireCompiled()
  proc mkJLeaf(): JExpr = jLeaf
  proc mkJPat(e: JExpr): JPattern = jExpr(e)
  proc mkJWithPat(p: JPattern): JExpr = jPat(p)
  proc jSize(e: JExpr): Nat = jExprSize(e)

doAssert jSize(mkJLeaf()) == 1
doAssert jSize(mkJWithPat(mkJPat(mkJLeaf()))) == 3
doAssert eponymCompiledRepr_jSize(mkJWithPat(mkJPat(mkJLeaf()))) == 3

echo "test_clause_mutual_joint: ok"
