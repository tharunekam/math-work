import Mathlib

namespace FleetHelpers.OccupancyCapError

theorem unit_pow_le_one (w : ℚ) (hw : 0 ≤ w) (h1 : w ≤ 1) (n : ℕ) :
    w ^ n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      calc
        w ^ n * w ≤ 1 * w := mul_le_mul_of_nonneg_right ih hw
        _ ≤ 1 := by simpa using h1

theorem unit_pow_antitone (w : ℚ) (hw : 0 ≤ w) (h1 : w ≤ 1) (n h : ℕ) :
    w ^ (n + h) ≤ w ^ n := by
  rw [pow_add]
  calc
    w ^ n * w ^ h ≤ w ^ n * 1 :=
      mul_le_mul_of_nonneg_left (unit_pow_le_one w hw h1 h) (pow_nonneg hw n)
    _ = w ^ n := mul_one _

/-- The finite geometric tail bound, with no division by the endpoint. -/
theorem one_sub_pow_le_mul (w : ℚ) (hw : 0 ≤ w) (h1 : w ≤ 1) (n : ℕ) :
    1 - w ^ n ≤ (n : ℚ) * (1 - w) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      calc
        1 - w ^ n * w = (1 - w ^ n) + w ^ n * (1 - w) := by ring
        _ ≤ (n : ℚ) * (1 - w) + 1 * (1 - w) :=
          add_le_add ih
            (mul_le_mul_of_nonneg_right (unit_pow_le_one w hw h1 n)
              (sub_nonneg.mpr h1))
        _ = ((n : ℚ) + 1) * (1 - w) := by ring

/-- Both pointwise upper estimates for a single omitted power. -/
theorem weighted_tail_bounds (w e : ℚ) (hw : 0 ≤ w) (h1 : w ≤ 1)
    (he : 0 ≤ e) (L n m : ℕ) (hnm : n ≤ m) :
    0 ≤ e * w ^ L * (1 - w ^ n) ∧
    e * w ^ L * (1 - w ^ n) ≤ e * w ^ L * (1 - w ^ m) ∧
    e * w ^ L * (1 - w ^ n) ≤ e * w ^ L * ((n : ℚ) * (1 - w)) := by
  have hscale : 0 ≤ e * w ^ L := mul_nonneg he (pow_nonneg hw L)
  have hp : w ^ m ≤ w ^ n := by
    calc
      w ^ m = w ^ (n + (m - n)) := by rw [Nat.add_sub_of_le hnm]
      _ ≤ w ^ n := unit_pow_antitone w hw h1 n (m - n)
  exact ⟨mul_nonneg hscale (sub_nonneg.mpr (unit_pow_le_one w hw h1 n)),
    mul_le_mul_of_nonneg_left (sub_le_sub_left hp 1) hscale,
    mul_le_mul_of_nonneg_left (one_sub_pow_le_mul w hw h1 n) hscale⟩

/-- One step of the product telescoping error envelope. -/
theorem two_factor_gap_bound (a b p q u ea eb : ℚ) (hp : 0 ≤ p)
    (hgapA : 0 ≤ a - p) (hA : a - p ≤ ea) (hB : b - q ≤ eb)
    (hb : 0 ≤ b) (hu : b ≤ u) :
    a * b - p * q ≤ ea * u + p * eb := by
  have hleft : (a - p) * b ≤ ea * u := by
    calc
      (a - p) * b ≤ (a - p) * u := mul_le_mul_of_nonneg_left hu hgapA
      _ ≤ ea * u := mul_le_mul_of_nonneg_right hA (hb.trans hu)
  calc
    a * b - p * q = (a - p) * b + p * (b - q) := by ring
    _ ≤ ea * u + p * eb :=
      add_le_add hleft (mul_le_mul_of_nonneg_left hB hp)

end FleetHelpers.OccupancyCapError
