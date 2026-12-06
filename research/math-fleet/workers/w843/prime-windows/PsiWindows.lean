import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R1
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Chebyshev error bounds and von Mangoldt mass in natural prime windows. -/

namespace Fleet687.PsiWindows

open Filter

/-- Schoenfeld's real error inequality, with its original threshold and constant. -/
def SchoenfeldBound : Prop :=
  ∀ x : ℝ, 73.2 ≤ x → |Chebyshev.psi x - x| < Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi)

theorem eventual_error_of_schoenfeld (bound : SchoenfeldBound) :
    ∀ᶠ x : ℝ in atTop, |Chebyshev.psi x - x| ≤ x ^ (9 / 16 : ℝ) := by
  have small := (Real.isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 16)).bound
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop (73.2 : ℝ), small] with x hx gain
  have xpos : 0 < x := by linarith
  change ‖Real.log x ^ (2 : ℝ)‖ ≤ 1 * ‖x ^ (1 / 16 : ℝ)‖ at gain
  rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg xpos.le _), one_mul] at gain
  calc
    _ ≤ Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi) := (bound x hx).le
    _ ≤ Real.sqrt x * Real.log x ^ 2 :=
      div_le_self (by positivity) (by linarith [Real.pi_gt_three])
    _ ≤ Real.sqrt x * x ^ (1 / 16 : ℝ) :=
      mul_le_mul_of_nonneg_left gain (Real.sqrt_nonneg x)
    _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add xpos]; norm_num

/-- A two-endpoint error bound leaves enough von Mangoldt mass inside an integral 5/8 window. -/
theorem canonical_mass_of_error
    (error : ∀ᶠ x : ℝ in atTop, |Chebyshev.psi x - x| ≤ x ^ (9 / 16 : ℝ)) :
    OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R1.H1 := by
  obtain ⟨threshold, bound⟩ := eventually_atTop.1 error
  have cofinal : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have growing : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 16 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp cofinal
  filter_upwards [cofinal.eventually_ge_atTop threshold, growing.eventually_ge_atTop 6] with n start large
  let t : ℝ := (n : ℝ) ^ (1 / 16 : ℝ)
  change threshold ≤ (n : ℝ) at start
  change 6 ≤ t at large
  have t1 : 1 ≤ t := by linarith
  have t0 : 0 ≤ t := by linarith
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have t16 : t ^ 16 = (n : ℝ) := by
    calc
      _ = ((n : ℝ) ^ (1 / 16 : ℝ)) ^ (16 : ℝ) := (Real.rpow_natCast _ 16).symm
      _ = (n : ℝ) ^ ((1 / 16 : ℝ) * 16) := (Real.rpow_mul n0 _ _).symm
      _ = _ := by norm_num
  have t9 : (n : ℝ) ^ (9 / 16 : ℝ) = t ^ 9 := by
    calc
      _ = (n : ℝ) ^ ((1 / 16 : ℝ) * 9) := by norm_num
      _ = ((n : ℝ) ^ (1 / 16 : ℝ)) ^ (9 : ℝ) := Real.rpow_mul n0 _ _
      _ = _ := Real.rpow_natCast _ 9
  let h := ⌊t ^ 10⌋₊
  have below : (h : ℝ) ≤ t ^ 10 := Nat.floor_le (pow_nonneg t0 _)
  have close : t ^ 10 < (h : ℝ) + 1 := Nat.lt_floor_add_one _
  have hn : (h : ℝ) ≤ n := below.trans ((pow_le_pow_right₀ t1 (by decide : 10 ≤ 16)).trans t16.le)
  have h8 : (h : ℝ) ^ 8 ≤ (n : ℝ) ^ 5 := by
    calc
      _ ≤ (t ^ 10) ^ 8 := pow_le_pow_left₀ (Nat.cast_nonneg h) below 8
      _ = (t ^ 16) ^ 5 := by ring
      _ = _ := by rw [t16]
  refine ⟨h, by exact_mod_cast h8, ?_⟩
  let y : ℝ := (n : ℝ) + h
  have yge : (n : ℝ) ≤ y := le_add_of_nonneg_right (Nat.cast_nonneg h)
  have yle : y ≤ 2 * (n : ℝ) := by dsimp [y]; linarith
  have ey : y ^ (9 / 16 : ℝ) ≤ 2 * t ^ 9 := by
    calc
      _ ≤ (2 * (n : ℝ)) ^ (9 / 16 : ℝ) := Real.rpow_le_rpow (n0.trans yge) yle (by norm_num)
      _ = (2 : ℝ) ^ (9 / 16 : ℝ) * t ^ 9 := by rw [Real.mul_rpow (by norm_num) n0, t9]
      _ ≤ 2 * t ^ 9 := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg t0 _)
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (9 / 16 : ℝ) ≤ 1))
  have atStart := (abs_le.mp (bound (n : ℝ) start)).2
  have atEnd := (abs_le.mp (bound y (start.trans yge))).1
  rw [t9] at atStart
  have unit : 1 ≤ t ^ 9 := one_le_pow₀ t1
  have scale : 6 * t ^ 9 ≤ t ^ 10 := by
    calc
      _ ≤ t * t ^ 9 := mul_le_mul_of_nonneg_right large (pow_nonneg t0 _)
      _ = _ := by ring
  have mass : t ^ 9 < Chebyshev.psi y - Chebyshev.psi n := by
    change -(y ^ (9 / 16 : ℝ)) ≤ Chebyshev.psi y - ((n : ℝ) + h) at atEnd
    linarith
  have raised := pow_lt_pow_left₀ mass (pow_nonneg t0 9) (by decide : (16 : ℕ) ≠ 0)
  have same : (n : ℝ) ^ 9 = (t ^ 9) ^ 16 := by rw [← t16]; ring
  rw [same, Nat.cast_add]
  exact raised

theorem canonical_mass_of_schoenfeld (bound : SchoenfeldBound) :
    OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1_H1_R1.H1 :=
  canonical_mass_of_error (eventual_error_of_schoenfeld bound)

end Fleet687.PsiWindows

#print axioms Fleet687.PsiWindows.eventual_error_of_schoenfeld
#print axioms Fleet687.PsiWindows.canonical_mass_of_error
#print axioms Fleet687.PsiWindows.canonical_mass_of_schoenfeld
