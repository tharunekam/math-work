import QuadraticMasks
import QuadraticShapes

namespace Erdos132.Seven

open Erdos132.FiveColors Erdos132.PlanarGram

/-- At x=2+√3 a vanishing four-anchor determinant forces either two
incident long edges or the complement of two incident long edges. -/
theorem root_three_anchor_graph (a b c d e f : Bool) (x : ℝ) (hx : 1 < x)
    (root : x^2-4*x+1 = 0)
    (zero : gramPolynomial (weight a x) (weight b x) (weight c x)
      (weight d x) (weight e x) (weight f x) = 0) :
    let p := quadraticRenumber a b c d e f
    let g := fourAdj a b c d e f
    Renumbers p g (fourAdj false false false false true true) ∨
      Renumbers p g (fourAdj false false true true true true) := by
  rw [shape_eq] at zero
  rcases (square_root_three_shapes _ x hx root).mp zero with h | h
  · exact Or.inl (adjacent_pair_mask _ _ _ _ _ _ h)
  · exact Or.inr (complement_adjacent_pair_mask _ _ _ _ _ _ h)

/-- At x=(3+√5)/2 the long edges form a path on all four vertices. -/
theorem golden_anchor_graph (a b c d e f : Bool) (x : ℝ) (hx : 1 < x)
    (root : x^2-3*x+1 = 0)
    (zero : gramPolynomial (weight a x) (weight b x) (weight c x)
      (weight d x) (weight e x) (weight f x) = 0) :
    Renumbers (quadraticRenumber a b c d e f) (fourAdj a b c d e f)
      (fourAdj false false true true false true) := by
  rw [shape_eq] at zero
  exact four_vertex_path_mask _ _ _ _ _ _ ((golden_ratio_shapes _ x hx root).mp zero)

end Erdos132.Seven

#print axioms Erdos132.Seven.root_three_anchor_graph
#print axioms Erdos132.Seven.golden_anchor_graph
