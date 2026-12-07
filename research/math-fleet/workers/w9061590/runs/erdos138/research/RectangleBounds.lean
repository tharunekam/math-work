import Rectangle

namespace Erdos138Rectangle

open Finset

/-- Lower bounds for the two integer window widths, before taking natural casts. -/
theorem width_lower {M k : ℕ} (hk : 0 < k) (hM : 20 * k ≤ M) :
    M ≤ 5 * (M / 4) ∧ M ≤ 5 * k * (M / 4 / k) := by
  have m20 : 20 ≤ M := by omega
  refine ⟨by omega, ?_⟩
  rw [Nat.div_div_eq_div_mul]
  have dk : 0 < 4 * k := by omega
  have width : 5 ≤ M / (4 * k) := (Nat.le_div_iff_mul_le dk).mpr (by omega)
  have remainder := Nat.mod_lt M dk
  have account := Nat.div_add_mod M (4 * k)
  have lo : 4 * k ≤ k * (M / (4 * k)) := by
    calc
      _ = k * 4 := Nat.mul_comm _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  nlinarith only [account, remainder, lo]

theorem mass_budget {M k P : ℕ} (hk : 0 < k) (hM : 20 * k ≤ M) (hP : P ≤ 4 * M) :
    P ^ 2 ≤ 400 * k * (M / 4) * (M / 4 / k) := by
  obtain ⟨lo, hi⟩ := width_lower hk hM
  have p := Nat.mul_le_mul hP hP
  have w := Nat.mul_le_mul lo hi
  nlinarith only [p, w]

/-- The normalized rectangle has mass at least `1/(400k)`. -/
theorem normalized_mass_lower {M k P : ℕ} [NeZero P] (hk : 0 < k)
    (hM : 20 * k ≤ M) (hP : P ≤ 4 * M) :
    1 / (400 * (k : ℝ)) ≤ ((P : ℝ) ^ 2)⁻¹ *
      ∑ x : ZMod P, ∑ r : ZMod P, triangle (M / 4) x * triangle (M / 4 / k) r := by
  rw [rectangle_mass, inv_mul_eq_div]
  have kpos : 0 < (k : ℝ) := by exact_mod_cast hk
  have pp : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  have ppos : 0 < (P : ℝ) := by exact_mod_cast pp
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have estimate : (P : ℝ) ^ 2 ≤ 400 * (k : ℝ) * ((M / 4 : ℕ) : ℝ) * ((M / 4 / k : ℕ) : ℝ) := by
    exact_mod_cast mass_budget hk hM hP
  nlinarith only [estimate]

#print axioms normalized_mass_lower
end Erdos138Rectangle
