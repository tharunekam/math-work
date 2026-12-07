import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R1
import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R2

/-! The same two endpoint estimates used in the five-eighths prime-gap
argument also give the strict von Mangoldt mass in the adjacent reduction.
The choice of natural width preserves the exact eighth-power constraint. -/

namespace Fleet687.PrimeMassTransfer

open Chebyshev Filter

/-- Nonprime prime powers have nonnegative von Mangoldt weights. -/
theorem nonprime_mass_mono : Monotone (fun x : ℝ => psi x - theta x) := by
  intro x y hxy
  rw [psi_sub_theta_eq_sum_not_prime, psi_sub_theta_eq_sum_not_prime]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hxy))
  · intro n _ _
    exact ArithmeticFunction.vonMangoldt_nonneg

open OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R2 in
/-- Transfer the four exact analytic inputs across the two registered reductions. -/
theorem mass_of_four_bounds (remainder : H1) (reflection : H2) (critical : H3) (zeros : H4) :
    OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R1.H1 := by
  have variation := zeros (critical reflection)
  filter_upwards [remainder, variation, eventually_ge_atTop (65537 : ℕ)] with n hr hz large
  let x : ℝ := n
  let h := x ^ ((5 : ℝ) / 8)
  let T := x ^ ((799 : ℝ) / 2128)
  let Z : ℝ → ℂ := fun y => ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ |ρ.im| ≤ T},
    (analyticOrderNatAt riemannZeta ρ : ℂ) * (y : ℂ) ^ ρ / ρ
  let d := theta (x+h) - theta x - h
  let z := Z (x+h) - Z x
  change ‖(d : ℂ) + z‖ ≤ h / 4 at hr
  change ‖z‖ ≤ h / 4 at hz
  have large_real : (65537 : ℝ) ≤ x := by exact_mod_cast large
  have x_pos : 0 < x := by linarith
  have h_pos : 0 < h := Real.rpow_pos_of_pos x_pos _
  have error : |d| ≤ h / 2 := by
    calc
      _ = ‖(d : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖((d : ℂ) + z) - z‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖(d : ℂ) + z‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ h / 2 := by linarith
  have lower := (abs_le.mp error).1
  dsimp only [d] at lower
  have monotonicity := nonprime_mass_mono (show x ≤ x+h by linarith)
  change psi x - theta x ≤ psi (x+h) - theta (x+h) at monotonicity
  have mass : h / 2 ≤ psi (x+h) - psi x := by linarith
  have floor_sum : ⌊x + h⌋₊ = n + ⌊h⌋₊ := by
    change ⌊(n : ℝ) + h⌋₊ = n + ⌊h⌋₊
    rw [add_comm (n : ℝ), Nat.floor_add_natCast h_pos.le, Nat.add_comm]
  rw [psi_eq_psi_coe_floor (x+h), floor_sum] at mass
  have eighth : h ^ 8 = x ^ 5 := by
    calc
      _ = h ^ (8 : ℝ) := (Real.rpow_natCast _ 8).symm
      _ = x ^ (((5 : ℝ) / 8) * 8) := (Real.rpow_mul x_pos.le _ _).symm
      _ = x ^ 5 := by norm_num
  have sixteenth : h ^ 16 = x ^ 10 := by
    calc
      _ = (h ^ 8) ^ 2 := by ring
      _ = (x ^ 5) ^ 2 := by rw [eighth]
      _ = x ^ 10 := by ring
  refine ⟨⌊h⌋₊, ?_, ?_⟩
  · have bounded := pow_le_pow_left₀ (Nat.cast_nonneg ⌊h⌋₊ : (0 : ℝ) ≤ _) (Nat.floor_le h_pos.le) 8
    rw [eighth] at bounded
    change (⌊h⌋₊ : ℝ) ^ 8 ≤ (n : ℝ) ^ 5 at bounded
    exact_mod_cast bounded
  · have margin : x ^ 9 < (h / 2) ^ 16 := by
      calc
        x ^ 9 = x ^ 9 * 1 := (mul_one _).symm
        _ < x ^ 9 * (x / 65536) :=
          mul_lt_mul_of_pos_left (by linarith) (pow_pos x_pos _)
        _ = (h / 2) ^ 16 := by rw [div_pow, sixteenth]; ring
    exact margin.trans_le (pow_le_pow_left₀ (by positivity) mass 16)

#print axioms nonprime_mass_mono
#print axioms mass_of_four_bounds

end Fleet687.PrimeMassTransfer
