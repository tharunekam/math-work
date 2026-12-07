import Mathlib

namespace FleetHelpers.SourcePrice

theorem pay_or_delete {K P p m t : ℝ} (hdef : 0 ≤ K*t-P*p)
    (hp : 0 ≤ p) (hP : 0 ≤ P) :
    min ((K*t-P*p)*m) (p*(K*t^2/2-P*m)) ≤ p*t*(K*t-P*p)/2 := by
  by_cases h : m ≤ p*t/2
  · apply (min_le_left _ _).trans
    nlinarith only [mul_le_mul_of_nonneg_left h hdef]
  · apply (min_le_right _ _).trans
    have hg : p*t/2 ≤ m := le_of_lt (lt_of_not_ge h)
    nlinarith only [mul_le_mul_of_nonneg_left hg (mul_nonneg hp hP)]

theorem one_source_cap {K P p t : ℝ} (hP : 0 < P) (ht : 0 ≤ t) :
    p*t*(K*t-P*p)/2 ≤ K^2*t^3/(8*P) := by
  apply (le_div_iff₀ (by positivity : 0 < 8*P)).2
  nlinarith only [mul_nonneg ht (sq_nonneg (K*t-2*P*p))]

noncomputable def countBound (K P n : ℝ) : ℝ := K/2-K^2/36-n*K^2/(8*P)

theorem two_small : countBound (13/4) 8 2 = 4615/4608 := by norm_num [countBound]
theorem two_optimal_price : countBound (72/17) 8 2 = 18/17 := by norm_num [countBound]
theorem two_sources : countBound 4 (36/5) 2 = 1 := by norm_num [countBound]
theorem one_source : countBound (11/3) (11/3) 1 = 649/648 := by norm_num [countBound]
theorem general_sources (n : ℝ) (hn : 0 < n) : countBound 4 (18*n/5) n = 1 := by
  unfold countBound
  field_simp [ne_of_gt hn]
  <;> ring

end FleetHelpers.SourcePrice
