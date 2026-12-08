module
public import ExteriorWeightProfile
public import ExteriorClassBalance
@[expose] public section
namespace Erdos552.ExteriorGraph

/-- A genuine C4-free host with a family of whole two-exterior leave squares
cannot have quotient degree 2 or 4 and the indicated component and exterior-size bounds. -/
theorem low_quotient_host_impossible {p s q : Nat} (F : Family p s q)
    (hq : q=2 ∨ q=4) (lo : q<p) (upper : p≤q*(q+1)/2+1) (size : s≤6*q+9) : False := by
  have hp : 0<p := by omega
  exact low_degree_from_incidence F hq lo upper size (principal_positive F hp)
    (principal_diagonal_bound F hp) (class_inactive F) (class_paired F)

end Erdos552.ExteriorGraph
#print axioms Erdos552.ExteriorGraph.low_quotient_host_impossible
