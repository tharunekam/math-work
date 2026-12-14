import Mathlib

namespace FleetHelpers.OccupancyRecursiveGlobalQuadruple

/-- Second Bonferroni bound for repeated identical factors. -/
theorem bonferroni_two (x : ℚ) (hx : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    (1 - x)^n ≤ 1 - (n : ℚ)*x + ((n : ℚ)*((n : ℚ)-1)/2)*x^2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hn : 0 ≤ (n : ℚ)*((n : ℚ)-1) := by
      by_cases h : n = 0
      · simp [h]
      · have h1 : (1 : ℚ) ≤ (n : ℚ) := by
          exact_mod_cast (show 1 ≤ n by omega)
        exact mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr h1)
    rw [pow_succ, Nat.cast_succ]
    calc
      (1-x)^n*(1-x) ≤
          (1-(n : ℚ)*x+((n : ℚ)*((n : ℚ)-1)/2)*x^2)*(1-x) :=
        mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx1)
      _ = 1-((n : ℚ)+1)*x+(((n : ℚ)+1)*(n : ℚ)/2)*x^2 -
          ((n : ℚ)*((n : ℚ)-1)/2)*x^3 := by ring
      _ ≤ 1-((n : ℚ)+1)*x+(((n : ℚ)+1)*((n : ℚ)+1-1)/2)*x^2 := by
        have hc : 0 ≤ ((n : ℚ)*((n : ℚ)-1)/2)*x^3 :=
          mul_nonneg (div_nonneg hn (by norm_num)) (pow_nonneg hx 3)
        nlinarith only [hc]

/-- Strict scalar inequality below the local excess cap. -/
theorem strict_small (r x : ℚ) (h1 : 1 < x) (hr : x < r) :
    x*(x-1) < r*(x-1) :=
  mul_lt_mul_of_pos_right hr (sub_pos.mpr h1)

/-- Strict scalar inequality beyond the local excess cap. -/
theorem strict_large (r x : ℚ) (hr : r < x) :
    (r-1)*x < r*(x-1) := by nlinarith only [hr]

/-- High-pair incidence residue forces at least two incident high pairs. -/
theorem high_degree_at_least_two (k d : ℕ) (h : d = 4 + 2*k)
    (hmod : d % 3 = 2) : 2 ≤ k := by omega

/-- Six high pairs cannot provide eighteen endpoints. -/
theorem six_high_pairs_impossible (s : ℕ) (h1 : 18 ≤ s)
    (h2 : s = 12) : False := by omega

end FleetHelpers.OccupancyRecursiveGlobalQuadruple
