import eponym_mac

# Recursion on a subterm of a constructor-patterned container
# element (`k(zero)` under `some(tFun(q, k))`) has no package IH:
# the package hypothesis is the motive at the element itself.
# It rejects by name rather than rewriting to the nested match's
# induction hypothesis.
eponymBlock:
  import "clause_container_element_tree.ep"
  runtimeType(Nat, int)
  runtimeOption(Option)
  runtimeList(List)
  runtimeIndexedFamily(Tree)
  requireCompiled()
  def(chead, Pi({n: Nat}, Tree[n] -> Nat)):
    clause([tLeaf], suc(zero))
    clause([tFun(m, k)], suc(chead(k(zero))))
    clause([tOpt(m, some(tFun(q, k)))], suc(chead(k(zero))))
    clause([tOpt(m, some(t))], suc(zero))
    clause([tOpt(m, none)], suc(zero))
    clause([tList(m, xs)], suc(zero))
