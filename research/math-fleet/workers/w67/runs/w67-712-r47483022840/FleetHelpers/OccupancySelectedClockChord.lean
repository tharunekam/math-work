import Mathlib

namespace FleetHelpers.OccupancySelectedClockChord

def chordSum (a b : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => b * chordSum a b n + a ^ (n + 1)

theorem chord_factor (a b : ℝ) (n : ℕ) :
    (b - a) * chordSum a b n = b ^ (n + 1) - a ^ (n + 1) := by
  induction n with
  | zero => simp [chordSum]
  | succ n ih =>
    change (b-a)*(b*chordSum a b n+a^(n+1)) = b^(n+1+1)-a^(n+1+1)
    calc
      _ = b*((b-a)*chordSum a b n)+(b-a)*a^(n+1) := by ring
      _ = b^(n+1+1)-a^(n+1+1) := by
        rw [ih, pow_succ b (n+1), pow_succ a (n+1)]
        ring

theorem endpoint_bound (a b x y u : ℝ)
    (ha : a ≤ x) (hb : b ≤ y) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    (1-u)*a+u*b ≤ (1-u)*x+u*y := by
  exact add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu1))
    (mul_le_mul_of_nonneg_left hb hu)

theorem chord_power_bound (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (L : ℕ) :
    x^L ≤ y^L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ, pow_succ]
    exact mul_le_mul ih hxy hx (pow_nonneg (hx.trans hxy) _)

theorem exact_rank14_gain :
    (999165554029858662892060178730 : ℚ) / 10^30 <
      999165554029888118899057285340 / 10^30 := by norm_num

end FleetHelpers.OccupancySelectedClockChord
