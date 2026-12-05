import IntrinsicGramCriterion
import GramDeterminantParity

namespace Erdos132.IntrinsicGramAnchors

open Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances)

/-- For a plane set with commensurable squared distances, the parity of the
valuation of a nondegenerate Gram determinant does not depend on the three anchors. -/
theorem anchor_independent_parity (A : Finset Plane) (o u v p r t : Plane)
    (ho : o ∈ A) (hu : u ∈ A) (hv : v ∈ A) (hp : p ∈ A) (hr : r ∈ A) (ht : t ∈ A)
    (L : ℝ) (pos : 0 < L) (q : Plane → Plane → ℚ)
    (table : ∀ x ∈ A, ∀ y ∈ A, L*(q x y : ℝ) = sqDist x y)
    (old : gramDeterminant (q u o) (q v o) (q u v) ≠ 0)
    (new : gramDeterminant (q r p) (q t p) (q r t) ≠ 0) :
    Odd (padicValRat 2 (gramDeterminant (q r p) (q t p) (q r t))) ↔
      Odd (padicValRat 2 (gramDeterminant (q u o) (q v o) (q u v))) := by
  have old' : discriminant (q u o) (q v o) (q u v) ≠ 0 := by
    rw [discriminant_eq_four_gram]
    exact mul_ne_zero (by norm_num) old
  have new' : discriminant (q r p) (q t p) (q r t) ≠ 0 := by
    rw [discriminant_eq_four_gram]
    exact mul_ne_zero (by norm_num) new
  obtain ⟨z,eq⟩ := change_of_anchors A o u v p r t ho hu hv hp hr ht L pos q table old'
  exact (odd_discriminant_iff _ _ _).symm.trans
    ((valuation_parity_of_square old' new' eq).trans (odd_discriminant_iff _ _ _))

/-- The parity is also unchanged if one re-expresses all three squared
lengths in another rational unit. -/
theorem rescale_parity (a b c s : ℚ) (ns : s ≠ 0) (nz : gramDeterminant a b c ≠ 0) :
    Odd (padicValRat 2 (gramDeterminant (s*a) (s*b) (s*c))) ↔
      Odd (padicValRat 2 (gramDeterminant a b c)) := by
  have change : gramDeterminant (s*a) (s*b) (s*c) = gramDeterminant a b c*s^2 := by
    unfold gramDeterminant
    ring
  apply valuation_parity_of_square nz _ change
  rw [change]
  exact mul_ne_zero nz (pow_ne_zero _ ns)

/-- Intrinsic Erdős 132 sufficient condition with the actual 2×2 Gram
determinant of any chosen noncollinear anchor triple. -/
theorem rare_of_odd_gram (A : Finset Plane) (o u v : Plane)
    (ho : o ∈ A) (hu : u ∈ A) (hv : v ∈ A) (L : ℝ) (pos : 0 < L)
    (rational : ∀ x ∈ A, ∀ y ∈ A, ∃ r : ℚ, L*(r : ℝ) = sqDist x y)
    (odd : Odd (padicValRat 2 (gramDeterminant (distanceLabel L u o) (distanceLabel L v o)
      (distanceLabel L u v)))) : A.card ≤ 2^(rareDistances A).card :=
  intrinsic A o u v ho hu hv L pos rational ((odd_discriminant_iff _ _ _).mpr odd)

end Erdos132.IntrinsicGramAnchors

#print axioms Erdos132.IntrinsicGramAnchors.anchor_independent_parity
#print axioms Erdos132.IntrinsicGramAnchors.rescale_parity
#print axioms Erdos132.IntrinsicGramAnchors.rare_of_odd_gram
