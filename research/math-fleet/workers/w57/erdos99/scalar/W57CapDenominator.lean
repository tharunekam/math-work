import Mathlib

/-! Arithmetic interfaces for the written original Voronoi-cap denominator budget.
The geometric cap, wheel, and lattice averaging statements are separate inputs.
No claim about the unrestricted Erdős 99 root is made here. -/

namespace W57.CapDenominator

theorem cover_budget {n b s Q S U h : ℝ}
    (hQ : 0 ≤ Q) (hh : 0 ≤ h)
    (hinc : n - b - 3 * s ≤ Q * S)
    (harea : 2 * h * S ≤ U) :
    2 * h * (n - b - 3 * s) ≤ Q * U := by
  calc
    2 * h * (n - b - 3 * s) ≤ 2 * h * (Q * S) :=
      mul_le_mul_of_nonneg_left hinc (by positivity)
    _ = Q * (2 * h * S) := by ring
    _ ≤ Q * U := mul_le_mul_of_nonneg_left harea hQ

theorem triangle_count_bridge {n b t low bad : ℕ}
    (htri : 2 * (n - b) ≤ t) (hcover : t ≤ 2 * (low + bad)) :
    n ≤ b + low + bad := by omega

theorem cap_scalar_lower {x m : ℝ}
    (hx : x ≤ ((1001 : ℝ) / 1000) ^ 2) (hm : m < 29 / 500) :
    (93 : ℝ) / 1000 < (2 / 3 - x / 2 - m) * (433 / 500) := by
  have hc : (93 : ℝ) / 1000 <
      (2 / 3 - ((1001 : ℝ) / 1000) ^ 2 / 2 - 29 / 500) * (433 / 500) := by
    norm_num
  linarith

theorem explicit_cover_fraction {n b s z : ℝ}
    (hn : 0 < n) (hb : b < (2 / 125) * n) (hz : z < (769 / 1000) * n)
    (hcover : n - b - z ≤ 3 * s) :
    n / 14 < s := by linarith

theorem explicit_budget_ratios {D r : ℝ}
    (hD : 24000000 ≤ D) (hr : r ≤ 1) :
    (500 / 651 : ℝ) * (1 + r / D) < 769 / 1000 := by
  have hDp : 0 < D := by linarith
  have h : r / D ≤ (1 : ℝ) / 24000000 := by
    apply (div_le_iff₀ hDp).2
    linarith
  linarith

theorem disk_shortening_polynomial {D a r : ℝ}
    (hD : 100 ≤ D) (ha : (238 : ℝ) / 100 < a) (ha' : a < 5 / 2)
    (hr : 4 * r < (232 : ℝ) / 100) (hr2 : 4 * r ^ 2 ≤ 4 / 3) :
    (D + 2 * r) ^ 2 < (D - 1 / 100) ^ 2 * (1 + a / D) := by
  have hDp : 0 < D := by linarith
  have hap : 0 < a := by linarith
  have hcoef : (1 : ℝ) / 25 < a - 2 / 100 - 4 * r := by linarith
  have hmain := mul_lt_mul_of_pos_right hcoef hDp
  have htail : -(1 : ℝ) / 20 < -(2 / 100) * a := by linarith
  have hsmall : 0 ≤ ((1 : ℝ) / 100) ^ 2 * a / D := by positivity
  have hexpand :
      (D - 1 / 100) ^ 2 * (1 + a / D) - (D + 2 * r) ^ 2 =
        (a - 2 / 100 - 4 * r) * D + (1 / 100 : ℝ) ^ 2 -
          (2 / 100) * a + (1 / 100 : ℝ) ^ 2 * a / D - 4 * r ^ 2 := by
    field_simp [ne_of_gt hDp] <;> ring
  linarith

end W57.CapDenominator
