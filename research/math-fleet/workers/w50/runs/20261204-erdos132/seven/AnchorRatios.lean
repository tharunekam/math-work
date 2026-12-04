import FiveColors
import GramConnector

namespace Erdos132.Seven

open Erdos132.FiveColors Erdos132.PlanarGram

private theorem ratio_polynomials (s : Shape) (x : ℝ) (hx : 1 < x)
    (hf : factor x s = 0) :
    x = 2 ∨ x = 3 ∨ x^2 - 4*x + 1 = 0 ∨ x^2 - 3*x + 1 = 0 := by
  have hp : 0 < x := by linarith
  have hplus : x + 1 ≠ 0 := by linarith
  cases s <;> simp [factor, mul_eq_zero, hp.ne', hplus] at hf <;> grind

/-- The normalized larger squared length of a four-point two-distance set has
one of these four values. The Boolean labels may be in any edge order induced
by the given numbering of the four sites. -/
theorem four_anchor_ratios (p : Fin 4 → Plane) (labels : Fin 4 → Fin 4 → Bool)
    {a x : ℝ} (ha : 0 < a) (hx : 1 < x)
    (lengths : ∀ i j, i ≠ j → sqDist (p i) (p j) = a * weight (labels i j) x) :
    x = 2 ∨ x = 3 ∨ x = 2 + Real.sqrt 3 ∨ x = (3 + Real.sqrt 5)/2 := by
  have hg := gram_at_scale p (fun i j => weight (labels i j) x) ha lengths
    0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [shape_eq] at hg
  rcases ratio_polynomials _ x hx hg with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · right; right; left
    have hs := Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))
    have hl := Real.sqrt_nonneg (3 : ℝ)
    have hp : 1 < Real.sqrt 3 := by nlinarith
    have prod : (x-2-Real.sqrt 3)*(x-2+Real.sqrt 3) = 0 := by nlinarith
    rcases mul_eq_zero.mp prod with z | z <;> linarith
  · right; right; right
    have hs := Real.sq_sqrt (by norm_num : 0 ≤ (5 : ℝ))
    have hl := Real.sqrt_nonneg (5 : ℝ)
    have hp : 1 < Real.sqrt 5 := by nlinarith
    have prod : (2*x-3-Real.sqrt 5)*(2*x-3+Real.sqrt 5) = 0 := by nlinarith
    rcases mul_eq_zero.mp prod with z | z <;> linarith

end Erdos132.Seven

#print axioms Erdos132.Seven.four_anchor_ratios
