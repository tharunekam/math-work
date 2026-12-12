import Mathlib

namespace W57.PeriodicRefill

/-- Convert the periodic center-density upper bound to a local gain budget.
The geometric periodization and the density theorem supply the hypothesis. -/
theorem periodic_gain_budget (m s c g : ℝ)
    (hm : 0 < m) (hs : 0 < s) (hc : 0 < c)
    (h : (m^2 + g) / (m^2 * s^2 * c) ≤ 1 / c) :
    g ≤ m^2 * (s^2 - 1) := by
  have hp : 0 < m^2 * s^2 * c := by positivity
  have hmul : (m^2 + g) * c ≤ (m^2 * s^2) * c := by
    simpa only [one_mul] using (div_le_div_iff₀ hp hc).mp h
  have hh : m^2 + g ≤ m^2 * s^2 := by
    by_contra! hbad
    exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_right hbad hc)
  nlinarith

/-- An integer gain cannot be positive below the one-center threshold. -/
theorem no_positive_gain (m s : ℝ) (g : ℕ)
    (h : (g : ℝ) ≤ m^2 * (s^2 - 1))
    (hsmall : m^2 * (s^2 - 1) < 1) : g = 0 := by
  by_contra hn
  have hg : 1 ≤ g := by omega
  have hgr : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  linarith

/-- The near-unit width yields exactly the squared-distance excess budget. -/
theorem near_square_bound (D s : ℝ) (hD : 0 < D)
    (hs : 1 ≤ s) (hnear : s ≤ 1 + 8/D) :
    s^2 - 1 ≤ (16*D + 64)/D^2 := by
  have hsum : 0 ≤ 1 + 8/D + s := by
    have hdiv : 0 ≤ (8 : ℝ)/D := by positivity
    linarith
  have hsq : s^2 ≤ (1 + 8/D)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hnear) hsum]
  calc
    s^2 - 1 ≤ (1 + 8/D)^2 - 1 := by linarith
    _ = (16*D + 64)/D^2 := by field_simp [ne_of_gt hD]; ring

/-- The reciprocal arithmetic denominator threshold is also a sufficient
period-index threshold for the no-positive-gain conclusion. -/
theorem small_period_from_near (D s m : ℝ) (hD : 0 < D)
    (hs : 1 ≤ s) (hnear : s ≤ 1 + 8/D)
    (hperiod : m^2 < D^2/(16*D+64)) :
    m^2 * (s^2 - 1) < 1 := by
  have hden : 0 < 16*D+64 := by positivity
  have hD2 : 0 < D^2 := by positivity
  have hnum := (lt_div_iff₀ hden).mp hperiod
  have hp : m^2 * ((16*D+64)/D^2) < 1 := by
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ hD2).mpr (by simpa only [one_mul] using hnum)
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (near_square_bound D s hD hs hnear) (sq_nonneg m)) hp

/-- Arithmetic interface for a strict cardinality deficit after deleting
a minimum cover of the residual diameter graph. -/
theorem residual_cover_gain (n cover : ℕ) (g : ℤ)
    (h : (n : ℤ) - (cover : ℤ) + g < (n : ℤ)) :
    g ≤ (cover : ℤ) - 1 := by omega

/-- Removing at most one matching edge per improvable endpoint. -/
theorem matching_protected_count (M bad removed kept : ℕ)
    (hsplit : M = removed + kept) (hinj : removed ≤ bad) :
    M - bad ≤ kept := by omega

/-- Explicit countermodel period m=L/8+2 has index below L^2. -/
theorem countermodel_budget (L : ℝ) (hL : 200 ≤ L) :
    (L/8+2)^2 * (1/L^2) < 1 := by
  have hpos : 0 < L := by linarith
  have hsmall : L/8+2 < L := by linarith
  have hsum : 0 < L + (L/8+2) := by linarith
  have hsquare : (L/8+2)^2 < L^2 := by
    nlinarith [mul_pos (sub_pos.mpr hsmall) hsum]
  rw [← mul_div_assoc, mul_one]
  exact (div_lt_iff₀ (by positivity : 0 < L^2)).mpr (by simpa only [one_mul] using hsquare)

end W57.PeriodicRefill
