import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R1
import Mathlib.NumberTheory.Chebyshev

/-! Taking the natural floor at the upper endpoint preserves the Chebyshev sum in the registered prime window. -/

namespace Fleet687.ClassicalGap

open Filter

/-- Passing to the integer endpoint preserves the entire Chebyshev sum. -/
theorem registered_mass_of_real_window
    (mass : ∀ᶠ n : ℕ in atTop,
      (n:ℝ)^((5:ℝ)/8)/2 ≤ Chebyshev.psi ((n:ℝ)+(n:ℝ)^((5:ℝ)/8)) - Chebyshev.psi n) :
    OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R1.H1 := by
  filter_upwards [mass, eventually_ge_atTop (65537 : ℕ)] with n hm large
  let s : ℝ := (n:ℝ)^((5:ℝ)/8)
  let h : ℕ := ⌊s⌋₊
  have n₀ : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have nlarge : 65536 < (n:ℝ) := by exact_mod_cast (show 65536 < n by omega)
  have s₀ : 0 ≤ s := Real.rpow_nonneg n₀ _
  have power (k q : ℕ) (hk : ((5:ℝ)/8) * k = q) : s^k = (n:ℝ)^q := by
    calc
      _ = s^(k:ℝ) := (Real.rpow_natCast _ k).symm
      _ = (n:ℝ)^(((5:ℝ)/8)*k) := (Real.rpow_mul n₀ _ _).symm
      _ = _ := by rw [hk, Real.rpow_natCast]
  have hlen : (h:ℝ)^8 ≤ (n:ℝ)^5 :=
    calc
      _ ≤ s^8 := pow_le_pow_left₀ (Nat.cast_nonneg h) (Nat.floor_le s₀) 8
      _ = _ := power 8 5 (by norm_num)
  refine ⟨h, by exact_mod_cast hlen, ?_⟩
  have floor_eq : ⌊(n:ℝ)+s⌋₊ = n+h := by
    rw [add_comm (n:ℝ) s, Nat.floor_add_natCast s₀]
    exact Nat.add_comm h n
  have at_end : Chebyshev.psi ((n:ℝ)+s) = Chebyshev.psi (n+h : ℕ) := by
    rw [Chebyshev.psi_eq_psi_coe_floor ((n:ℝ)+s), floor_eq]
  change s/2 ≤ Chebyshev.psi ((n:ℝ)+s) - Chebyshev.psi n at hm
  rw [at_end] at hm
  have raised := pow_le_pow_left₀ (div_nonneg s₀ (by norm_num : (0:ℝ) ≤ 2)) hm 16
  have strict : (n:ℝ)^9 * 65536 < (n:ℝ)^10 := by
    rw [show (n:ℝ)^10 = (n:ℝ)^9 * n by ring]
    exact mul_lt_mul_of_pos_left nlarge (pow_pos (by linarith) 9)
  have scaled : (n:ℝ)^9 < (s/2)^16 := by
    rw [div_pow, power 16 10 (by norm_num), show (2:ℝ)^16 = 65536 by norm_num]
    exact (lt_div_iff₀ (by norm_num)).2 strict
  exact scaled.trans_le raised

#print axioms registered_mass_of_real_window

end Fleet687.ClassicalGap
