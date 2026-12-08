import Mathlib

namespace Erdos552

open scoped BigOperators

/-- The scalar trace endgame after removing a rational trace-zero bulk. -/
theorem nonsquare_bulk_rank_trace_bound {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (d K : ℝ) (hd : 0 ≤ d) (hK : 0 ≤ K)
    (htrace : d ≤ -(∑ i, x i)) (hsq : ∀ i, (x i)^2 ≤ K) :
    d^2 ≤ (Fintype.card ι : ℝ)^2 * K := by
  have hb (i : ι) : -x i ≤ Real.sqrt K := by
    by_contra! h
    have h₁ : 0 < -x i - Real.sqrt K := by linarith
    have h₂ : 0 < -x i + Real.sqrt K := by
      linarith [Real.sqrt_nonneg K]
    nlinarith [mul_pos h₁ h₂, Real.sq_sqrt hK, hsq i]
  have hs : (∑ i, -x i) ≤ ∑ _i : ι, Real.sqrt K :=
    Finset.sum_le_sum (fun i _ => hb i)
  rw [Finset.sum_neg_distrib] at hs
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hle : d ≤ (Fintype.card ι : ℝ) * Real.sqrt K := htrace.trans hs
  have hn : 0 ≤ (Fintype.card ι : ℝ) * Real.sqrt K := by positivity
  calc
    d^2 ≤ ((Fintype.card ι : ℝ) * Real.sqrt K)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hn hd)]
    _ = (Fintype.card ι : ℝ)^2 * K := by rw [mul_pow, Real.sq_sqrt hK]

/-- An explicit threshold for the rank-five polarity-star candidates. -/
theorem nonsquare_bulk_star_threshold (q h : ℝ) (hh : 1 ≤ h)
    (hq : 34*h+14 ≤ q) :
    16*((2*h+1)*q-h^2) < (q+1-h)^2 := by
  have hq0 : 0 ≤ q := by linarith
  have h₁ : 0 ≤ q * (q-(34*h+14)) :=
    mul_nonneg hq0 (sub_nonneg.mpr hq)
  have h₂ : 1 ≤ h^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ h+1 by linarith)]
  nlinarith [sq_nonneg (h-1)]

#print axioms Erdos552.nonsquare_bulk_rank_trace_bound
#print axioms Erdos552.nonsquare_bulk_star_threshold

end Erdos552
