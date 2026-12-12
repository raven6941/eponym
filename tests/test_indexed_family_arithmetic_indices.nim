## Indexed-family closure (#867): suc/add/mul constructor indices.
##
## Before this slice the descriptor index language admitted only
## literal, direct-argument, and addition indices, so the Vec-cons
## shape `Fam (suc n)` and any `mul` index rejected at the
## `runtimeIndexedFamily` declaration even though Vec length indices
## already admitted suc/add/mul. These pins cover construction,
## boundary validation (wrong index rejected at typed and direct
## boundaries), Vec payloads at product lengths, and eliminators —
## index-independent and dependent (Vec-valued) motives — over
## suc/mul constructors.
import eponym_mac
import eponym_embed

eponymBlock:
  import "fixtures/runtime_indexed_family_arithmetic.ep"
  runtimeType(Nat, int)
  runtimeVector(Vec)
  runtimeIndexedFamily(Fam)
  runtimeIndexedFamily(GFam)
  requireCompiled()

  proc mkEmpty(): Fam[zero] = famEmpty
  proc mkNode(n: Nat, x: Nat, c: Fam[n]): Fam[suc(n)] = famNode(n, x, c)
  proc mkMul(n: Nat, m: Nat, c: Fam[n]): Fam[mul(n, m)] = famMul(n, m, c)
  proc mkGrid(n: Nat, m: Nat, cells: Vec[Nat, mul(n, m)]):
      Fam[mul(n, m)] = famGrid(n, m, cells)
  proc passSuc(n: Nat, c: Fam[suc(n)]): Fam[suc(n)] = c
  proc passMul(n: Nat, m: Nat, c: Fam[mul(n, m)]): Fam[mul(n, m)] = c
  proc famSize(n: Nat, v: Fam[n]): Nat =
    famElim (lam(i: Nat) => lam(node: Fam[i]) => Nat) zero (lam(k: Nat) => lam(x: Nat) => lam(child: Fam[k]) => lam(ih: Nat) => suc(ih)) (lam(k: Nat) => lam(m: Nat) => lam(child: Fam[k]) => lam(ih: Nat) => ih) (lam(k: Nat) => lam(m: Nat) => lam(cells: Vec Nat (mul k m)) => mul(k, m)) n v
  proc gEmptyV(): GFam[zero] = gEmpty
  proc gNodeV(n: Nat, x: Nat, c: GFam[n]): GFam[suc(n)] = gNode(n, x, c)
  proc gToVec(n: Nat, v: GFam[n]): Vec[Nat, n] =
    gFamElim (lam(i: Nat) => lam(node: GFam[i]) => Vec Nat i) (vecnil[Nat]()) (lam(k: Nat) => lam(x: Nat) => lam(child: GFam[k]) => lam(ih: Vec Nat k) => cons[Nat, k](x, ih)) n v

let one = mkNode(0, 5, mkEmpty())
doAssert runtimeIndexedFamilyIndex(one) == 1
doAssert runtimeIndexedFamilyIndex(passSuc(0, one)) == 1

let six = mkMul(2, 3, mkNode(1, 7, mkNode(0, 5, mkEmpty())))
doAssert runtimeIndexedFamilyIndex(six) == 6
doAssert runtimeIndexedFamilyIndex(passMul(2, 3, six)) == 6
doAssert famSize(6, six) == 2

let grid = mkGrid(2, 3, @[1, 2, 3, 4, 5, 6])
doAssert runtimeIndexedFamilyIndex(grid) == 6
doAssert famSize(6, grid) == 6

# Wrong index at the typed boundary rejects, suc and mul alike.
var rejected = false
try:
  discard passSuc(1, one)
except ValueError:
  rejected = true
doAssert rejected
rejected = false
try:
  discard passMul(2, 4, six)
except ValueError:
  rejected = true
doAssert rejected
# Wrong-length Vec payload at a product index rejects.
rejected = false
try:
  discard mkGrid(2, 3, @[1, 2, 3])
except ValueError:
  rejected = true
doAssert rejected

# Dependent motive: the eliminator result representation (Vec length)
# changes with the index; each fold node is checked against it.
doAssert gToVec(2, gNodeV(1, 10, gNodeV(0, 20, gEmptyV()))) == @[10, 20]
doAssert gToVec(0, gEmptyV()).len == 0

echo "indexed-family arithmetic indices ok"
