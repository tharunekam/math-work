module

public import ExteriorClassBalance
import all ExteriorClassBalance

public section

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

/-- The degree weights at both endpoints of any core edge are positive, and
the pointwise exterior-neighbor equation bounds each by the same integer. -/
theorem endpoint_sum_bounds (F : Family p s q) (hp : 0<p) :
    2 ≤ 4*p-(q*q+q+1) ∧ 4*p-(q*q+q+1) ≤ 2*((4*p)/(q+1)) := by
  let u : Fin (4*p) := ⟨0,by omega⟩
  obtain ⟨x,y,_,row,weight⟩ := core_gives_pair F u
  have xpos := positive_at_edge F ((row x).mpr (Or.inl rfl))
  have ypos := positive_at_edge F ((row y).mpr (Or.inr rfl))
  have xcap := exterior_degree_cap F x
  have ycap := exterior_degree_cap F y
  omega

/-- No structural quotient hypotheses are required for the low-degree
parameter ranges. They follow directly from the two exterior neighbors. -/
theorem low_family_parameters (F : Family p s q) (hp : 0<p) (low : q=2 ∨ q=4) :
    (q=2 ∧ 3≤p ∧ p≤4) ∨ (q=4 ∧ 6≤p ∧ p≤8) := by
  have bound := endpoint_sum_bounds F hp
  rcases low with rfl | rfl
  · change 2≤4*p-7 ∧ 4*p-7 ≤ 2*(4*p/3) at bound
    exact Or.inl ⟨rfl,by omega,by omega⟩
  · change 2≤4*p-21 ∧ 4*p-21 ≤ 2*(4*p/5) at bound
    exact Or.inr ⟨rfl,by omega,by omega⟩

end Erdos552.ExteriorGraph

#print axioms Erdos552.ExteriorGraph.endpoint_sum_bounds
#print axioms Erdos552.ExteriorGraph.low_family_parameters
