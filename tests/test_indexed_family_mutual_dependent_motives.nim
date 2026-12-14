## Indexed-family closure (#867): dependent mutual-group motives.
##
## Before this slice the generated mutual fold admitted only
## index-independent motive results shared by every member, so a
## mutual eliminator whose motives mention each member's index --
## `Vec Nat i` for both families, a Sigma or callback whose Vec
## length follows the index, rebuilding each family at its own
## index -- checked but rejected at codegen. The fold now validates
## each node's result against that node's expected index through
## the shared boundary walk (shape and indexed-family obligations;
## a callable result gets the invocation adapter), for Nat groups,
## Bool groups, and mixed Nat/Bool groups. Motives depending on
## the scrutinee value still fail closed (see the value-motive
## negative fixture), as do motives whose host carriers differ
## between members (the bad-motive fixture).
import eponym_mac
import eponym_embed

proc expectReject(name: string, f: proc()) =
  var rejected = false
  try:
    f()
  except ValueError:
    rejected = true
  doAssert rejected, name & " must be rejected"

# Host forgeries: an empty seq at any claimed length, and an
# identity that relabels a node's index.
proc hostEmpty(n: int): seq[int] = @[]
proc hostForgeAny[T](n: int, v: T): T = v
proc hostForgeAnyBool[T](b: bool, v: T): T = v

# Nat group: Expr/Pattern, each motive mentioning the index.
eponymBlock:
  import "fixtures/runtime_mutual_family_group.ep"
  import "../lib/vec.ep"
  runtimeType(Nat, int)
  runtimeVector(Vec)
  runtimeIndexedFamilyGroup(Expr, Pattern)
  requireCompiled()
  postulate(forgeLen, Pi(k: Nat, Vec[Nat, k]))
  bindPostulate(forgeLen, hostEmpty, Nat, Vec)
  postulate(forgePattern, Pi(k: Nat, Pi(v: Pattern[zero], Pattern[k])))
  bindPostulate(forgePattern, hostForgeAny, Nat, Pattern, Pattern)
  proc mkLeaf(): Expr[zero] = eLeaf
  proc mkValue(n: Nat, value: Nat): Expr[n] = eValue(n, value)
  proc mkPattern(n: Nat, e: Expr[n]): Pattern[n] = pExpr(n, e)
  proc mkViaPattern(n: Nat, p: Pattern[n]): Expr[n] = ePattern(n, p)
  proc rep(k: Nat, x: Nat): Vec[Nat, k] =
    natElim (lam(i: Nat) => Vec Nat i) (vecnil[Nat]()) (lam(i: Nat) => lam(ih: Vec Nat i) => cons[Nat, i](x, ih)) k
  proc mkSig(n: Nat, xs: Vec[Nat, n]): Sig(k: Nat, Vec[Nat, n]) =
    (n, xs)

  # Vec motive for both members.
  proc exprToVec(n: Nat, e: Expr[n]): Vec[Nat, n] =
    exprElim (lam(i: Nat) => lam(node: Expr[i]) => Vec Nat i) (lam(i: Nat) => lam(node: Pattern[i]) => Vec Nat i) (vecnil[Nat]()) (lam(k: Nat) => lam(p: Pattern[k]) => lam(ih: Vec Nat k) => ih) (lam(k: Nat) => lam(value: Nat) => rep(k, value)) (lam(k: Nat) => lam(e2: Expr[k]) => lam(ih: Vec Nat k) => ih) n e
  proc patternToVec(n: Nat, p: Pattern[n]): Vec[Nat, n] =
    patternElim (lam(i: Nat) => lam(node: Expr[i]) => Vec Nat i) (lam(i: Nat) => lam(node: Pattern[i]) => Vec Nat i) (vecnil[Nat]()) (lam(k: Nat) => lam(p2: Pattern[k]) => lam(ih: Vec Nat k) => ih) (lam(k: Nat) => lam(value: Nat) => rep(k, value)) (lam(k: Nat) => lam(e: Expr[k]) => lam(ih: Vec Nat k) => ih) n p
  # Sigma motive for both members.
  proc exprToSigma(n: Nat, e: Expr[n]): Sig(k: Nat, Vec[Nat, n]) =
    exprElim (lam(i: Nat) => lam(node: Expr[i]) => Sig(k: Nat, Vec Nat i)) (lam(i: Nat) => lam(node: Pattern[i]) => Sig(k: Nat, Vec Nat i)) (mkSig(zero, vecnil[Nat]())) (lam(k: Nat) => lam(p: Pattern[k]) => lam(ih: Sig(k2: Nat, Vec Nat k)) => ih) (lam(k: Nat) => lam(value: Nat) => mkSig(k, rep(k, value))) (lam(k: Nat) => lam(e2: Expr[k]) => lam(ih: Sig(k2: Nat, Vec Nat k)) => ih) n e
  # Callback motive for both members.
  proc exprToCb(n: Nat, e: Expr[n]): Pi(y: Nat, Vec[Nat, n]) =
    exprElim (lam(i: Nat) => lam(node: Expr[i]) => Pi(y: Nat, Vec Nat i)) (lam(i: Nat) => lam(node: Pattern[i]) => Pi(y: Nat, Vec Nat i)) (lam(y: Nat) => vecnil[Nat]()) (lam(k: Nat) => lam(p: Pattern[k]) => lam(ih: Pi(y: Nat, Vec Nat k)) => ih) (lam(k: Nat) => lam(value: Nat) => lam(y: Nat) => rep(k, value)) (lam(k: Nat) => lam(e2: Expr[k]) => lam(ih: Pi(y: Nat, Vec Nat k)) => ih) n e
  # Family motive: rebuild each member at its own index.
  proc exprRebuild(n: Nat, e: Expr[n]): Expr[n] =
    exprElim (lam(i: Nat) => lam(node: Expr[i]) => Expr i) (lam(i: Nat) => lam(node: Pattern[i]) => Pattern i) eLeaf (lam(k: Nat) => lam(p: Pattern[k]) => lam(ih: Pattern[k]) => ePattern(k, ih)) (lam(k: Nat) => lam(value: Nat) => eValue(k, value)) (lam(k: Nat) => lam(e2: Expr[k]) => lam(ih: Expr[k]) => pExpr(k, ih)) n e
  proc patternRebuild(n: Nat, p: Pattern[n]): Pattern[n] =
    patternElim (lam(i: Nat) => lam(node: Expr[i]) => Expr i) (lam(i: Nat) => lam(node: Pattern[i]) => Pattern i) eLeaf (lam(k: Nat) => lam(p2: Pattern[k]) => lam(ih: Pattern[k]) => ePattern(k, ih)) (lam(k: Nat) => lam(value: Nat) => eValue(k, value)) (lam(k: Nat) => lam(e: Expr[k]) => lam(ih: Expr[k]) => pExpr(k, ih)) n p

  # Forged method results: per-node validation must reject each.
  proc exprToVecForged(n: Nat, e: Expr[n]): Vec[Nat, n] =
    exprElim (lam(i: Nat) => lam(node: Expr[i]) => Vec Nat i) (lam(i: Nat) => lam(node: Pattern[i]) => Vec Nat i) (vecnil[Nat]()) (lam(k: Nat) => lam(p: Pattern[k]) => lam(ih: Vec Nat k) => ih) (lam(k: Nat) => lam(value: Nat) => forgeLen(k)) (lam(k: Nat) => lam(e2: Expr[k]) => lam(ih: Vec Nat k) => ih) n e
  proc patternRebuildForged(n: Nat, p: Pattern[n]): Pattern[n] =
    patternElim (lam(i: Nat) => lam(node: Expr[i]) => Expr i) (lam(i: Nat) => lam(node: Pattern[i]) => Pattern i) eLeaf (lam(k: Nat) => lam(p2: Pattern[k]) => lam(ih: Pattern[k]) => ePattern(k, ih)) (lam(k: Nat) => lam(value: Nat) => eValue(k, value)) (lam(k: Nat) => lam(e: Expr[k]) => lam(ih: Expr[k]) => forgePattern(k, pExpr(zero, eLeaf))) n p
  proc exprToCbForged(n: Nat, e: Expr[n]): Pi(y: Nat, Vec[Nat, n]) =
    exprElim (lam(i: Nat) => lam(node: Expr[i]) => Pi(y: Nat, Vec Nat i)) (lam(i: Nat) => lam(node: Pattern[i]) => Pi(y: Nat, Vec Nat i)) (lam(y: Nat) => vecnil[Nat]()) (lam(k: Nat) => lam(p: Pattern[k]) => lam(ih: Pi(y: Nat, Vec Nat k)) => ih) (lam(k: Nat) => lam(value: Nat) => lam(y: Nat) => forgeLen(k)) (lam(k: Nat) => lam(e2: Expr[k]) => lam(ih: Pi(y: Nat, Vec Nat k)) => ih) n e

let exprTwo = mkViaPattern(2, mkPattern(2, mkValue(2, 7)))
doAssert exprToVec(2, exprTwo) == @[7, 7]
doAssert exprToVec(0, mkLeaf()) == newSeq[int]()
doAssert patternToVec(2, mkPattern(2, mkValue(2, 7))) == @[7, 7]
doAssert exprToSigma(2, exprTwo) == (2, @[7, 7])
doAssert exprToCb(2, exprTwo)(9) == @[7, 7]
doAssert runtimeIndexedFamilyIndex(exprRebuild(2, exprTwo)) == 2
doAssert runtimeIndexedFamilyIndex(
  patternRebuild(2, mkPattern(2, mkValue(2, 7)))) == 2

expectReject("forged Vec motive result in mutual fold",
  proc() = discard exprToVecForged(2, mkValue(2, 7)))
expectReject("forged family motive result in mutual fold",
  proc() = discard patternRebuildForged(2, mkPattern(2, mkValue(2, 7))))
expectReject("forged callback motive result in mutual fold",
  proc() = discard exprToCbForged(2, mkValue(2, 7))(9))

# Bool group and mixed Nat/Bool group: rebuild motives at each
# member's own index, with a forged relabel rejected per node.
eponymBlock:
  import "fixtures/runtime_mutual_bool_family_group.ep"
  runtimeType(Nat, int)
  runtimeType(Bool, bool)
  runtimeIndexedFamilyGroup(Ping, Pong)
  runtimeIndexedFamilyGroup(Count, FlagM)
  requireCompiled()
  postulate(forgePing, Pi(b: Bool, Pi(v: Ping[false], Ping[b])))
  bindPostulate(forgePing, hostForgeAnyBool, Bool, Ping, Ping)
  postulate(forgeFlagM, Pi(b: Bool, Pi(v: FlagM[true], FlagM[b])))
  bindPostulate(forgeFlagM, hostForgeAnyBool, Bool, FlagM, FlagM)
  proc mkOff(): Ping[false] = pingOff
  proc mkPongOn(x: Nat): Pong[true] = pongOn(x)
  proc mkPing(b: Bool, p: Pong[b]): Ping[b] = pingPong(b, p)
  proc pingRebuild(b: Bool, v: Ping[b]): Ping[b] =
    pingElim (lam(i: Bool) => lam(node: Ping[i]) => Ping i) (lam(i: Bool) => lam(node: Pong[i]) => Pong i) pingOff (lam(k: Bool) => lam(p: Pong[k]) => lam(ih: Pong[k]) => pingPong(k, ih)) (lam(k: Bool) => lam(p: Pong[(not k)]) => lam(ih: Pong[(not k)]) => pingNot(k, ih)) (lam(k: Bool) => lam(p: Pong[k]) => lam(ih: Pong[k]) => pingGateTrue(k, ih)) (lam(x: Nat) => pongOn(x)) (lam(k: Bool) => lam(p: Ping[k]) => lam(ih: Ping[k]) => pongPing(k, ih)) b v
  proc pingRebuildForged(b: Bool, v: Ping[b]): Ping[b] =
    pingElim (lam(i: Bool) => lam(node: Ping[i]) => Ping i) (lam(i: Bool) => lam(node: Pong[i]) => Pong i) pingOff (lam(k: Bool) => lam(p: Pong[k]) => lam(ih: Pong[k]) => forgePing(k, pingOff)) (lam(k: Bool) => lam(p: Pong[(not k)]) => lam(ih: Pong[(not k)]) => pingNot(k, ih)) (lam(k: Bool) => lam(p: Pong[k]) => lam(ih: Pong[k]) => pingGateTrue(k, ih)) (lam(x: Nat) => pongOn(x)) (lam(k: Bool) => lam(p: Ping[k]) => lam(ih: Ping[k]) => pongPing(k, ih)) b v
  proc mkFlagMOn(x: Nat): FlagM[true] = flagMOn(x)
  proc mkCountFlag(n: Nat, f: FlagM[true]): Count[n] = countFlag(n, f)
  proc mkFlagMCount(b: Bool, n: Nat, c: Count[n]): FlagM[b] =
    flagMCount(b, n, c)
  proc countRebuild(n: Nat, v: Count[n]): Count[n] =
    countElim (lam(i: Nat) => lam(node: Count[i]) => Count i) (lam(i: Bool) => lam(node: FlagM[i]) => FlagM i) countLeaf (lam(k: Nat) => lam(f: FlagM[true]) => lam(ih: FlagM[true]) => countFlag(k, ih)) (lam(x: Nat) => flagMOn(x)) (lam(k: Bool) => lam(n2: Nat) => lam(c: Count[n2]) => lam(ih: Count[n2]) => flagMCount(k, n2, ih)) n v
  proc flagMRebuild(b: Bool, v: FlagM[b]): FlagM[b] =
    flagMElim (lam(i: Nat) => lam(node: Count[i]) => Count i) (lam(i: Bool) => lam(node: FlagM[i]) => FlagM i) countLeaf (lam(k: Nat) => lam(f: FlagM[true]) => lam(ih: FlagM[true]) => countFlag(k, ih)) (lam(x: Nat) => flagMOn(x)) (lam(k: Bool) => lam(n: Nat) => lam(c: Count[n]) => lam(ih: Count[n]) => flagMCount(k, n, ih)) b v
  proc flagMRebuildForged(b: Bool, v: FlagM[b]): FlagM[b] =
    flagMElim (lam(i: Nat) => lam(node: Count[i]) => Count i) (lam(i: Bool) => lam(node: FlagM[i]) => FlagM i) countLeaf (lam(k: Nat) => lam(f: FlagM[true]) => lam(ih: FlagM[true]) => countFlag(k, ih)) (lam(x: Nat) => flagMOn(x)) (lam(k: Bool) => lam(n: Nat) => lam(c: Count[n]) => lam(ih: Count[n]) => forgeFlagM(k, flagMOn(zero))) b v

doAssert runtimeIndexedFamilyIndex(
  pingRebuild(true, mkPing(true, mkPongOn(3)))) == 1
doAssert runtimeIndexedFamilyIndex(pingRebuild(false, mkOff())) == 0
doAssert runtimeIndexedFamilyIndex(
  countRebuild(2, mkCountFlag(2, mkFlagMOn(5)))) == 2
doAssert runtimeIndexedFamilyIndex(
  flagMRebuild(false, mkFlagMCount(false, 2,
    mkCountFlag(2, mkFlagMOn(5))))) == 0

expectReject("forged Bool family motive result in mutual fold",
  proc() = discard pingRebuildForged(true, mkPing(true, mkPongOn(3))))
expectReject("forged mixed-group family motive result",
  proc() = discard flagMRebuildForged(false,
    mkFlagMCount(false, 0, countRebuild(0, mkCountFlag(0, mkFlagMOn(1))))))

echo "indexed-family mutual dependent motives ok"
