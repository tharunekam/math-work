import Mathlib

/-! # Transfer of critical-density thresholds under dilation by three -/

namespace Erdos1191Research

open Filter
open scoped Topology

noncomputable def criticalScale (n : ℕ) : ℝ := Real.sqrt ((n : ℝ) / Real.log (n : ℝ))

/-- The eventual lower-bound transfer needed by the perfect difference set
reduction. The construction of a perfect difference set is external to this lemma.
Testing every `d < c * sqrt (1/3)` gives the lower bound on the liminf. -/
theorem perfect_difference_threshold_transfer (A P err : ℕ → ℝ) {c d : ℝ}
    (hc : 0 ≤ c) (hd : d < c * Real.sqrt (1 / 3 : ℝ))
    (hA : ∀ᶠ m : ℕ in atTop, c * criticalScale m ≤ A m)
    (hP : ∀ᶠ n : ℕ in atTop, A (n / 3) - err n ≤ P n)
    (herr : Tendsto (fun n : ℕ => err n / criticalScale n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, d < P n / criticalScale n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hA
  have hsmall : Tendsto (fun n : ℕ => (2 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hfrac : Tendsto (fun n : ℕ => (1 - 2 / (n : ℝ)) / 3) atTop (𝓝 (1 / 3 : ℝ)) := by
    simpa using (hsmall.const_sub 1).div_const 3
  have hlower : Tendsto
      (fun n : ℕ => c * Real.sqrt ((1 - 2 / (n : ℝ)) / 3) - err n / criticalScale n)
      atTop (𝓝 (c * Real.sqrt (1 / 3 : ℝ))) := by
    simpa using ((Real.continuous_sqrt.continuousAt.tendsto.comp hfrac).const_mul c).sub herr
  filter_upwards [hlower.eventually (lt_mem_nhds hd), hP, eventually_ge_atTop (3*N+6)]
    with n hlt hp hn
  let m := n / 3
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hmN : N ≤ m := by dsimp [m]; omega
  have hmn : m ≤ n := by dsimp [m]; omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hm0 : (0 : ℝ) < m := by linarith
  have hlogm := Real.log_pos hm1
  have hlogn := Real.log_pos (lt_of_lt_of_le hm1 hmn')
  have hlogs := Real.log_le_log hm0 hmn'
  have hspos : 0 < criticalScale n :=
    Real.sqrt_pos.2 (div_pos hn0 hlogn)
  have hround : (n : ℝ) ≤ 3 * (m : ℝ) + 2 := by
    exact_mod_cast (show n ≤ 3*m+2 by dsimp [m]; omega)
  have hratio : (1 - 2 / (n : ℝ)) / 3 ≤ (m : ℝ) / n := by
    calc
      (1 - 2 / (n : ℝ)) / 3 = (((n : ℝ) - 2) / 3) / n := by
        field_simp [hn0.ne'] <;> ring
      _ ≤ (m : ℝ) / n := div_le_div_of_nonneg_right (by linarith) hn0.le
  have hscale : Real.sqrt ((m : ℝ) / n) * criticalScale n ≤ criticalScale m := by
    unfold criticalScale
    rw [← Real.sqrt_mul (div_nonneg hm0.le hn0.le)]
    apply Real.sqrt_le_sqrt
    calc
      ((m : ℝ) / n) * ((n : ℝ) / Real.log n) = (m : ℝ) / Real.log n := by
        field_simp [hn0.ne', hlogn.ne']
      _ ≤ (m : ℝ) / Real.log m := div_le_div_of_nonneg_left hm0.le hlogm hlogs
  have hcoeff := (Real.sqrt_le_sqrt hratio).trans ((le_div_iff₀ hspos).2 hscale)
  apply hlt.trans_le
  calc
    c * Real.sqrt ((1 - 2 / (n : ℝ)) / 3) - err n / criticalScale n
        ≤ c * (criticalScale m / criticalScale n) - err n / criticalScale n :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left hcoeff hc) _
    _ = (c * criticalScale m - err n) / criticalScale n := by ring
    _ ≤ P n / criticalScale n := div_le_div_of_nonneg_right
      ((sub_le_sub_right (hN m hmN) (err n)).trans hp) hspos.le

end Erdos1191Research
