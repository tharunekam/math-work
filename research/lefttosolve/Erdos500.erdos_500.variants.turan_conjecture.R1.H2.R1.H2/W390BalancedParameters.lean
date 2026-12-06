import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

namespace W390BalancedParameters

/-- An explicit denominator for the class size in balanced refinement. -/
noncomputable def blockDenominator (K : ℕ) (η : ℝ) : ℕ :=
  ⌊8 * (9 * (K : ℝ) + 3) / η⌋₊ + 1 + K + 1

theorem label_count_lt (K : ℕ) (η : ℝ) : K < blockDenominator K η := by
  unfold blockDenominator
  omega

/-- Bounds for the same integer choice at every host size. -/
theorem denominator_bounds {K : ℕ} (hK : 1 ≤ K) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) :
    9 * (K : ℝ) + 3 < (η / 8) * blockDenominator K η ∧
    72 * (K : ℝ) / η < blockDenominator K η ∧
    (blockDenominator K η : ℝ) ≤ 99 * K / η := by
  let x : ℝ := 8 * (9 * (K : ℝ) + 3) / η
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hxη : x * η = 8 * (9 * (K : ℝ) + 3) := div_mul_cancel₀ _ hη.ne'
  have dcast : (blockDenominator K η : ℝ) = (⌊x⌋₊ : ℝ) + (K : ℝ) + 2 := by
    dsimp only [blockDenominator, x]
    push_cast
    ring
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have strict : x < (blockDenominator K η : ℝ) := by
    rw [dcast]
    linarith only [Nat.lt_floor_add_one x, hk]
  have upper : (blockDenominator K η : ℝ) ≤ x + (K : ℝ) + 2 := by
    rw [dcast]
    linarith only [Nat.floor_le hx]
  have strictMul := mul_lt_mul_of_pos_right strict hη
  have upperMul := mul_le_mul_of_nonneg_right upper hη.le
  have hkη : (K : ℝ) * η ≤ (K : ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hη1 (Nat.cast_nonneg K : (0 : ℝ) ≤ K)
  refine ⟨?_, (div_lt_iff₀ hη).mpr ?_, (le_div_iff₀ hη).mpr ?_⟩
  · nlinarith only [strictMul, hxη]
  · nlinarith only [strictMul, hxη]
  · nlinarith only [upperMul, hxη, hkη, hη1, hk]

/-- Density allowed by the balanced-repair selection inequality. -/
noncomputable def balancedDensity (K : ℕ) (η : ℝ) : ℝ :=
  1 / (8 * (2 * (blockDenominator K η : ℝ)) ^ 4)

theorem density_lower_bound {K : ℕ} (hK : 1 ≤ K) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) :
    η ^ 4 / (128 * (99 : ℝ) ^ 4 * (K : ℝ) ^ 4) ≤ balancedDensity K η := by
  let D := blockDenominator K η
  have hD : 0 < D := lt_of_le_of_lt (Nat.zero_le K) (label_count_lt K η)
  have hkpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have bound : (D : ℝ) * η ≤ 99 * (K : ℝ) :=
    (le_div_iff₀ hη).mp (denominator_bounds hK hη hη1).2.2
  have hp := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg D) hη.le) bound 4
  change η ^ 4 / (128 * (99 : ℝ) ^ 4 * (K : ℝ) ^ 4) ≤ 1 / (8 * (2 * (D : ℝ)) ^ 4)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    η ^ 4 * (8 * (2 * (D : ℝ)) ^ 4) = 128 * ((D : ℝ) * η) ^ 4 := by ring
    _ ≤ 128 * (99 * (K : ℝ)) ^ 4 := mul_le_mul_of_nonneg_left hp (by norm_num)
    _ = 1 * (128 * (99 : ℝ) ^ 4 * (K : ℝ) ^ 4) := by ring

end W390BalancedParameters
