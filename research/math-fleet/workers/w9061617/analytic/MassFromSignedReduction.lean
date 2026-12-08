import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R2
import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R1
import Mathlib

/-!
The four hypotheses of W843's signed five-eighths reduction also give the exact
registered Chebyshev mass statement. This reuses W843's integer-endpoint
argument (source c6745478/49e24204) and its signed explicit-formula estimates.
The comparison of increments uses the nonnegativity of the von Mangoldt sum
over nonprimes in Mathlib. Both registered statements retain their exact types.
-/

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


open Chebyshev Finset

private theorem higherPrimePowerError_mono :
    Monotone (fun x : ℝ => psi x - theta x) := by
  intro x y hxy
  change psi x - theta x ≤ psi y - theta y
  rw [psi_sub_theta_eq_sum_not_prime, psi_sub_theta_eq_sum_not_prime]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ <| Finset.Ioc_subset_Ioc_right (Nat.floor_mono hxy)
  · simp

open OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R2 in
theorem registered_mass_of_signed_reduction (remainder : H1) (reflect : H2)
    (criticalOfReflection : H3) (zerosOfCritical : H4) :
    OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R1.H1 := by
  apply registered_mass_of_real_window
  have zeros := zerosOfCritical (criticalOfReflection reflect)
  filter_upwards [remainder, zeros, eventually_ge_atTop (2 : ℕ)] with n hr hz large
  let x : ℝ := n
  let h := x^((5:ℝ)/8)
  let T := x^((799:ℝ)/2128)
  let Z : ℝ → ℂ := fun y => ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ |ρ.im| ≤ T},
      (analyticOrderNatAt riemannZeta ρ : ℂ) * (y:ℂ)^ρ / ρ
  let d : ℝ := theta (x+h) - theta x - h
  let z : ℂ := Z (x+h) - Z x
  change ‖(d:ℂ)+z‖ ≤ h/4 at hr
  change ‖z‖ ≤ h/4 at hz
  have x₀ : 0 < x := by
    change (0 : ℝ) < (n : ℝ)
    exact_mod_cast (show 0 < n by omega)
  have h₀ : 0 < h := Real.rpow_pos_of_pos x₀ _
  have err : |d| ≤ h/2 := by
    calc
      _ = ‖(d:ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖((d:ℂ)+z)-z‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖(d:ℂ)+z‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ h/2 := by linarith
  have comparison := higherPrimePowerError_mono (show x ≤ x+h by linarith)
  change psi x - theta x ≤ psi (x+h) - theta (x+h) at comparison
  change h/2 ≤ psi (x+h) - psi x
  have lower := (abs_le.mp err).1
  dsimp only [d] at lower
  linarith

#print axioms registered_mass_of_signed_reduction
end Fleet687.ClassicalGap
