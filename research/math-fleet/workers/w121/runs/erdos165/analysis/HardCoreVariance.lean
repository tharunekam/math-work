import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace W121.HardCoreVariance

/-- Mixed difference of the available cardinality when two removals commute. -/
theorem residual_mixed_difference {V : Type*} [DecidableEq V] (R A B : Finset V)
    (hA : A ⊆ R) (hB : B ⊆ R) :
    (R.card : ℤ) - (R \ A).card - (R \ B).card + (R \ (A ∪ B)).card =
      (A ∩ B).card := by
  have hAB : A ∪ B ⊆ R := Finset.union_subset hA hB
  rw [Finset.card_sdiff_of_subset hA, Finset.card_sdiff_of_subset hB,
    Finset.card_sdiff_of_subset hAB]
  have ha := Finset.card_le_card hA
  have hb := Finset.card_le_card hB
  have hab := Finset.card_le_card hAB
  have hadd := Finset.card_union_add_card_inter A B
  omega

section Algebra
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

private theorem two_corners (l x y : F) :
    l * (x-y)^2 ≤ (1+l) * (x^2+l*y^2) := by
  nlinarith only [sq_nonneg (x+l*y)]

/-- Weighted Cauchy bound on a four-corner mixed difference. The four
weights are the relative masses under the hard-core measure. -/
theorem four_corners (l a b c d : F) (hl : 0 ≤ l) :
    l^2 * (a-b-c+d)^2 ≤ (1+l)^2 * (a^2+l*b^2+l*c^2+l^2*d^2) := by
  calc
    _ = l * (l * ((a-b)-(c-d))^2) := by ring
    _ ≤ l * ((1+l)*((a-b)^2+l*(c-d)^2)) :=
      mul_le_mul_of_nonneg_left (two_corners l (a-b) (c-d)) hl
    _ = (1+l)*(l*(a-b)^2+l*(l*(c-d)^2)) := by ring
    _ ≤ (1+l)*((1+l)*(a^2+l*b^2)+l*((1+l)*(c^2+l*d^2))) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact add_le_add (two_corners l a b)
        (mul_le_mul_of_nonneg_left (two_corners l c d) hl)
    _ = _ := by ring

/-- Algebraic part of the exact regression correction. Here v,w are the
size and extension variances, t their covariance, and h the error after
regressing the extension size on the independent-set size. -/
theorem score_regression (l m v w t h e : F)
    (hcov : l*t = v-m)
    (hscore : v-2*l*t+l^2*w = (1+l)*m+2*l^2*e)
    (hreg : v*h = v*w-t^2) :
    m^2 = v*((1+l)*m+l^2*(2*e-h)) := by
  calc
    m^2 = (v-l*t)^2 := by rw [show m = v-l*t from by linarith only [hcov]]
    _ = v*(v-2*l*t+l^2*w) - l^2*(v*w-t^2) := by ring
    _ = _ := by rw [hscore, ← hreg]; ring

end Algebra
end W121.HardCoreVariance

#print axioms W121.HardCoreVariance.residual_mixed_difference
#print axioms W121.HardCoreVariance.four_corners
#print axioms W121.HardCoreVariance.score_regression
