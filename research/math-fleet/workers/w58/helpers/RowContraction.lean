import Mathlib

/-! Scalar consequences of the direction-replacement construction. Here x
is the excess over half density and s is the signed square imbalance. -/

namespace MathFleet.W58.RowContraction

/-- If the same price bounds all contractions of a feasible point, the
excess is bounded quantitatively. This version has no division by s. -/
theorem excess_sq_of_price (x s λ b : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hs : s ≤ 1) (hλ : 0 ≤ λ)
    (cap : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t*x - λ*t^2*s ≤ b) :
    x^2 ≤ 4*(λ+1)*b := by
  let t := x / (2*(λ+1))
  have hpos : 0 < 2*(λ+1) := by linarith
  have ht0 : 0 ≤ t := div_nonneg hx hpos.le
  have ht1 : t ≤ 1 := by
    change x / (2*(λ+1)) ≤ 1
    apply (div_le_iff₀ hpos).mpr
    linarith
  have ht : t*(2*(λ+1)) = x := (div_mul_cancel₀ x hpos.ne')
  have hcost : λ*t^2*s ≤ λ*t^2 := by
    simpa using mul_le_mul_of_nonneg_left hs (mul_nonneg hλ (sq_nonneg t))
  have lower : (λ+1)*t^2 ≤ b := by
    have hv := cap t ht0 ht1
    rw [← ht] at hv
    nlinarith only [hv, hcost, sq_nonneg t]
  calc
    x^2 = (4*(λ+1))*((λ+1)*t^2) := by rw [← ht]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lower (by linarith)

/-- Closure of the limiting graph statistics under independent replacement
of complete coordinate directions. -/
def ClosedUnderReplacement (K : ℝ → ℝ → Prop) : Prop :=
  ∀ x s, K x s → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → K (t*x) (t^2*s)

/-- One fixed price detects a positive excess whenever the two statistics
have their graph-theoretic bounds and the feasible set is closed under
replacement. The graph interpretation of the closure is proved in the
research note. -/
theorem fixed_price_iff (K : ℝ → ℝ → Prop) (λ : ℝ) (hλ : 0 ≤ λ)
    (closed : ClosedUnderReplacement K)
    (ranges : ∀ x s, K x s → x ≤ 1 ∧ 0 ≤ s ∧ s ≤ 1) :
    (∀ x s, K x s → x-λ*s ≤ 0) ↔ (∀ x s, K x s → x ≤ 0) := by
  constructor
  · intro cap x s h
    by_contra! pos
    have z := excess_sq_of_price x s λ 0 pos.le (ranges x s h).1
      (ranges x s h).2.2 hλ (fun t ht0 ht1 => by
        simpa only [mul_assoc] using cap (t*x) (t^2*s) (closed x s h t ht0 ht1))
    nlinarith only [z, sq_pos_of_pos pos]
  · intro h x s hs
    have bound := h x s hs
    have nonneg := mul_nonneg hλ (ranges x s hs).2.1
    linarith

#print axioms excess_sq_of_price
#print axioms fixed_price_iff
end MathFleet.W58.RowContraction
