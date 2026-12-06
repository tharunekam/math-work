import W390BinaryDecay
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

namespace W390SharpParameters

noncomputable def blockWidth (ρ : ℝ) : ℕ := ⌈1 / ρ⌉₊

noncomputable def logarithm (ρ : ℝ) : ℕ := Nat.clog 2 (blockWidth ρ) + 4

noncomputable def columnCount (ρ : ℝ) : ℕ := 16 * blockWidth ρ * logarithm ρ

theorem blockWidth_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < blockWidth ρ := by
  have h : 1 ≤ ⌈1 / ρ⌉₊ := Nat.one_le_ceil_iff.mpr (by positivity)
  change 0 < ⌈1 / ρ⌉₊
  omega

theorem blockWidth_mul {ρ : ℝ} (hρ : 0 < ρ) :
    1 ≤ (blockWidth ρ : ℝ) * ρ := by
  change 1 ≤ (⌈1 / ρ⌉₊ : ℝ) * ρ
  exact (div_le_iff₀ hρ).mp (Nat.le_ceil (1 / ρ))

theorem blockWidth_le {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    (blockWidth ρ : ℝ) ≤ 2 / ρ := by
  have hunit : (1 : ℝ) ≤ 1 / ρ :=
    (le_div_iff₀ hρ).mpr (by simpa only [one_mul] using hρ1)
  calc
    (blockWidth ρ : ℝ) ≤ 1 / ρ + 1 :=
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / ρ)).le
    _ ≤ 1 / ρ + 1 / ρ := add_le_add_left hunit _
    _ = 2 / ρ := by ring

theorem logarithm_ge_four (ρ : ℝ) : 4 ≤ logarithm ρ := by
  unfold logarithm
  omega

theorem blockWidth_le_pow (ρ : ℝ) :
    blockWidth ρ ≤ 2 ^ (logarithm ρ - 4) := by
  simpa only [logarithm, Nat.add_sub_cancel] using
    Nat.le_pow_clog (by decide : 1 < 2) (blockWidth ρ)

theorem columnCount_ge {ρ : ℝ} (hρ : 0 < ρ) : 64 ≤ columnCount ρ := by
  have hB : 1 ≤ blockWidth ρ := blockWidth_pos hρ
  calc
    64 = 16 * 1 * 4 := by norm_num
    _ ≤ 16 * blockWidth ρ * logarithm ρ :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 16 hB) (logarithm_ge_four ρ)

theorem column_decay {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    (1 - ρ) ^ columnCount ρ ≤ (1 / 2 : ℝ) ^ (16 * logarithm ρ) := by
  exact W390BinaryDecay.sixteen_blocks_decay hρ.le hρ1
    (blockWidth ρ) (logarithm ρ) (blockWidth_mul hρ)

end W390SharpParameters
