module

public import FiniteConnectedHost
public import TightEquitableHost
public import SmallUpperPairExclusion
public import LowHostExclusion

@[expose] public section

namespace Erdos552.ExteriorGraph

/-- The structure, exterior count and elementary equitable arithmetic reduce
all even nonzero quotients to λ at most q. The bound is needed only in the
small degrees up to sixteen. -/
theorem quotient_zero_of_small_lower {p s q : Nat} (F : Family p s q) (hp : 0<p) (even : q%2=0)
    (lower : 6≤q → q≤16 → q<4*p-(q*q+q+1)) : q=0 := by
  by_cases zero : q=0
  · exact zero
  by_cases small : q≤4
  · exact False.elim (host_degree_five_or_seven_impossible F hp (by omega))
  have six : 6≤q := by omega
  by_cases large : 256≤q
  · exact False.elim (tight_equitable_host_excluded F hp even large)
  have hi : q≤254 := by omega
  by_cases middle : 18≤q
  · exact False.elim (finite_host_excluded F hp even middle hi)
  have tiny : q≤16 := by omega
  by_cases gap : q+4<4*p-(q*q+q+1)
  · exact False.elim (finite_connected_host_excluded F even six hi gap)
  have pos := principal_positive F hp
  have strict := lower six tiny
  let k := q/2
  have kq : q=2*k := by dsimp [k]; omega
  have qq : q*q=4*(k*k) := by rw [kq]; grind only
  have top : 4*p-(q*q+q+1)=q+3 := by omega
  exact False.elim (small_principal_top_excluded F hp even six tiny top)

#print axioms quotient_zero_of_small_lower

end Erdos552.ExteriorGraph
