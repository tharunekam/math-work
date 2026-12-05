import Mathlib

/-! Scalar and finite-mixture estimates for the normalized matching-cost queue. -/

open scoped BigOperators

namespace WastlundPathMoments

/-- Every positive-rate hold has normalized exponential mean at most one. -/
theorem first_event_price_le_one (m n k s q : ℝ)
    (hk : 0 < k) (hs : 0 < s) (hsk : s ≤ k) (hkn : k ≤ n)
    (hsm : s ≤ m) (hqs : q ≤ s) (hrate : 0 < m-s+q) :
    m*n*q / (k*(n-k+s)*(m-s+q)) ≤ 1 := by
  have hn : 0 ≤ n := le_trans hk.le hkn
  have hstage : 0 < n-k+s := by linarith
  have hactive : m*q ≤ s*(m-s+q) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsm) (sub_nonneg.mpr hqs)]
  have hside : n*s ≤ k*(n-k+s) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hkn) (sub_nonneg.mpr hsk)]
  apply (div_le_iff₀ (by positivity)).2
  calc
    m*n*q = n*(m*q) := by ring
    _ ≤ n*(s*(m-s+q)) := mul_le_mul_of_nonneg_left hactive hn
    _ = (n*s)*(m-s+q) := by ring
    _ ≤ k*(n-k+s)*(m-s+q) := mul_le_mul_of_nonneg_right hside hrate.le
    _ = 1*(k*(n-k+s)*(m-s+q)) := by ring

/-- Esscher tilting each conditional exponential preserves a uniform upper bound. -/
theorem tilted_price_le (a x : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hx : x < 1) :
    a / (1-x*a) ≤ 1 / (1-x) := by
  have hx1 : 0 < 1-x := sub_pos.mpr hx
  have hd : 0 < 1-x*a := by
    by_cases hz : a = 0
    · simp [hz]
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
      nlinarith [mul_pos hap hx1]
  apply (div_le_div_iff₀ hd hx1).2
  nlinarith

/-- The tangent inequality for a weighted collection of conditional waiting times. -/
theorem moment_tangent {ι : Type*} (s : Finset ι) (p a : ι → ℝ) (b : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) :
    2*b*(∑ i ∈ s, p i*a i) - b^2*(∑ i ∈ s, p i) ≤ ∑ i ∈ s, p i*(a i)^2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  nlinarith [mul_nonneg (hp i hi) (sq_nonneg (a i-b))]

/-- Apply with indices (path, slot), weights equal to the path probability, and padded slots. -/
theorem mixture_second_moment {ι : Type*} (s : Finset ι) (p a : ι → ℝ) (n : ℝ)
    (hn : 0 < n) (hp : ∀ i ∈ s, 0 ≤ p i) (hmass : (∑ i ∈ s, p i) = n) :
    (∑ i ∈ s, p i*a i)^2 / n ≤ ∑ i ∈ s, p i*(a i)^2 := by
  let m := ∑ i ∈ s, p i*a i
  have ht := moment_tangent s p a (m/n) hp
  rw [hmass] at ht
  change 2*(m/n)*m-(m/n)^2*n ≤ ∑ i ∈ s, p i*(a i)^2 at ht
  calc
    m^2/n = 2*(m/n)*m-(m/n)^2*n := by field_simp [ne_of_gt hn]; ring
    _ ≤ ∑ i ∈ s, p i*(a i)^2 := ht

/-- The rectangular mean bound supplies a variance constant independent of both dimensions. -/
theorem rank_variance_floor (m k : ℝ) (hk : 0 < k) (hmean : (k+1)/2 ≤ m) :
    k/8 ≤ m^2/(2*k) := by
  apply (le_div_iff₀ (by positivity)).2
  have h : 0 ≤ m-k/2 := by linarith
  have hp : 0 ≤ m+k/2 := by linarith
  nlinarith [mul_nonneg h hp]

end WastlundPathMoments
