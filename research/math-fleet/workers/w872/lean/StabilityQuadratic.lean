import Mathlib

/-!
# Quadratic bounds for reconstruction from differences

In the geometric application, `m` is the number of labels, `k` is the maximum
number covered by one translate or reflected translate, and `e` counts missing
unordered difference pairs. The outside-neighbor estimate supplies `hcross`.
Counting common neighbors of a good edge supplies `hmean` in the small-error
regime. The arithmetic lemmas keep those two geometric inputs explicit.
-/

namespace W872StabilityQuadratic

/-- The neighborhood bound selects the positive square-root branch. -/
theorem quadratic_gap {m k e : ℝ} (hm : 2 < m)
    (hcross : (m - k) * (k - 2) ≤ e)
    (hmean : m + 2 - 4 * e / m ≤ 2 * k)
    (hsmall : e ≤ (m - 2) ^ 2 / 8) :
    Real.sqrt ((m - 2) ^ 2 - 4 * e) ≤ 2 * k - m - 2 := by
  have hmpos : 0 < m := by linarith only [hm]
  have hratio : 4 * e / m < (m - 2) / 2 := by
    apply (div_lt_iff₀ hmpos).2
    nlinarith only [hsmall, hm]
  have hdisc : 0 ≤ (m - 2) ^ 2 - 4 * e := by
    nlinarith only [hsmall, sq_nonneg (m - 2)]
  have hsquare : (m - 2) ^ 2 - 4 * e ≤ (2 * k - m - 2) ^ 2 := by
    nlinarith only [hcross]
  have hpos : 0 < 2 * k - m - 2 := by
    by_contra! hnonpos
    have hleft : 0 < (m - 2) / 2 + (2 * k - m - 2) := by
      linarith only [hmean, hratio]
    have hright : 0 < (m - 2) / 2 - (2 * k - m - 2) := by
      linarith only [hm, hnonpos]
    nlinarith only [mul_pos hleft hright, hsmall, hsquare, sq_nonneg (m - 2)]
  by_contra! hlt
  have hsum : 0 < Real.sqrt ((m - 2) ^ 2 - 4 * e) + (2 * k - m - 2) := by
    linarith only [hpos, Real.sqrt_nonneg ((m - 2) ^ 2 - 4 * e)]
  nlinarith only [mul_pos (sub_pos.mpr hlt) hsum, Real.sq_sqrt hdisc, hsquare]

/-- Upper bound for the number of labels outside a best translate. -/
theorem outside_count_le {m k e : ℝ} (hm : 2 < m)
    (hcross : (m - k) * (k - 2) ≤ e)
    (hmean : m + 2 - 4 * e / m ≤ 2 * k)
    (hsmall : e ≤ (m - 2) ^ 2 / 8) :
    m - k ≤ (m - 2 - Real.sqrt ((m - 2) ^ 2 - 4 * e)) / 2 := by
  linarith only [quadratic_gap hm hcross hmean hsmall]

/-- A missed label costs at least `m - 3` bad pairs for `m ≥ 9`.
The neighborhood estimate is needed only when the small-error test passes. -/
theorem missing_pair_gap {m k e : ℝ} (hm : 9 ≤ m) (hk : k ≤ m - 1)
    (hcross : (m - k) * (k - 2) ≤ e)
    (hmean : e ≤ (m - 2) ^ 2 / 8 → m + 2 - 4 * e / m ≤ 2 * k) :
    m - 3 ≤ e := by
  by_cases hsmall : e ≤ (m - 2) ^ 2 / 8
  · have hm2 : 2 < m := by linarith only [hm]
    have hbound := outside_count_le hm2 hcross (hmean hsmall) hsmall
    have hk3 : 0 ≤ k - 3 := by
      linarith only [hbound, Real.sqrt_nonneg ((m - 2) ^ 2 - 4 * e), hm]
    have hmiss : 0 ≤ m - k - 1 := by linarith only [hk]
    nlinarith only [mul_nonneg hmiss hk3, hcross]
  · have hlarge : (m - 2) ^ 2 / 8 < e := lt_of_not_ge hsmall
    have h9 : 0 ≤ m - 9 := by linarith only [hm]
    have h3 : 0 ≤ m - 3 := by linarith only [hm]
    nlinarith only [hlarge, mul_nonneg h9 h3]

/-- Natural-number form with the geometric inequalities stated over the reals. -/
theorem missing_pair_gap_nat {m k e : ℕ} (hm : 9 ≤ m) (hk : k < m)
    (hcross : ((m : ℝ) - (k : ℝ)) * ((k : ℝ) - 2) ≤ (e : ℝ))
    (hmean : (e : ℝ) ≤ ((m : ℝ) - 2) ^ 2 / 8 →
      (m : ℝ) + 2 - 4 * (e : ℝ) / (m : ℝ) ≤ 2 * (k : ℝ)) :
    m - 3 ≤ e := by
  have hm' : (9 : ℝ) ≤ m := by exact_mod_cast hm
  have hstep : k + 1 ≤ m := by omega
  have hk' : (k : ℝ) + 1 ≤ m := by exact_mod_cast hstep
  have hgap := missing_pair_gap (k := (k : ℝ)) hm'
    (by linarith only [hk']) hcross hmean
  have hreal : (m : ℝ) ≤ (e : ℝ) + 3 := by linarith only [hgap]
  have hnat : m ≤ e + 3 := by exact_mod_cast hreal
  omega

/-- Parseval identifies the squared power-spectrum discrepancy with four times
the number of missing unordered differences for equal-sized B₃ sets. -/
theorem spectral_gap {m k e discrepancy : ℝ} (hm : 9 ≤ m) (hk : k ≤ m - 1)
    (hcross : (m - k) * (k - 2) ≤ e)
    (hmean : e ≤ (m - 2) ^ 2 / 8 → m + 2 - 4 * e / m ≤ 2 * k)
    (hparseval : discrepancy = 4 * e) :
    4 * (m - 3) ≤ discrepancy := by
  linarith only [hparseval, missing_pair_gap hm hk hcross hmean]

end W872StabilityQuadratic
