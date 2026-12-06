import W390AnchorBlocks
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option

namespace W390LabelCardinality

open W390AnchorBlocks

/-- A center index, including the uncovered case, and one bit per center. -/
theorem rowLabel_card (m : ℕ) :
    Fintype.card (RowLabel m) = (m + 1) * 2 ^ m := by
  simp only [RowLabel, Fintype.card_prod, Fintype.card_option, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool]

/-- Each anchor stores one row label, with one further bit per cross pair. -/
theorem anchorLabel_card (k l m : ℕ) :
    Fintype.card (AnchorLabel k l m) =
      ((m + 1) * 2 ^ m) ^ (k + l) * 2 ^ (k * l) := by
  simp only [AnchorLabel, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_option]
  rw [pow_add ((m + 1) * 2 ^ m) k l, pow_mul (2 : ℕ) k l]
  exact (Nat.mul_assoc _ _ _).symm

private theorem succ_le_two_pow (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ]
    have hpos : 0 < 2 ^ m := Nat.pow_pos (by decide)
    omega

/-- A bit-count upper bound valid also for empty anchor samples and center sets. -/
theorem anchorLabel_card_le (k l m : ℕ) :
    Fintype.card (AnchorLabel k l m) ≤ 2 ^ (2 * m * (k + l) + k * l) := by
  rw [anchorLabel_card]
  have hbase : (m + 1) * 2 ^ m ≤ 2 ^ (2 * m) := by
    calc
      (m + 1) * 2 ^ m ≤ 2 ^ m * 2 ^ m :=
        Nat.mul_le_mul_right _ (succ_le_two_pow m)
      _ = 2 ^ (2 * m) := by rw [← pow_add, two_mul]
  calc
    _ ≤ (2 ^ (2 * m)) ^ (k + l) * 2 ^ (k * l) :=
      Nat.mul_le_mul_right _ (pow_le_pow_left₀ (Nat.zero_le _) hbase _)
    _ = 2 ^ (2 * m * (k + l) + k * l) := by
      rw [pow_add (2 : ℕ) (2 * m * (k + l)) (k * l), pow_mul (2 : ℕ) (2 * m) (k + l)]

end W390LabelCardinality
