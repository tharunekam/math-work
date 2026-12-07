module
public import PrefixCutoff
@[expose] public section
namespace Erdos28.PrefixCutoff

theorem closeJoin {fuel n : Nat} {p : Prefix}
    (added : feasible fuel (n+1) (insert n p) = false)
    (skipped : p.sums.testBit n = false ∨ feasible fuel (n+1) p = false) :
    feasible (fuel+1) n p = false := by
  rcases skipped with h | h <;> simp [feasible, added, h]

end Erdos28.PrefixCutoff
