import AbelShell
import ChebyshevTheta

namespace Fleet687.Bonferroni

open Finset Real

private theorem corrected_shell {a X : ℕ} (ha : 128 ≤ a) (hx : 2^a ≤ X) :
    (∑ p ∈ (Ioc (2^a) X).filter Nat.Prime,(p:ℝ)⁻¹) ≤
      (701/600)*Real.log (Real.log X/Real.log ((2:ℝ)^a)) + 2/(a:ℝ) := by
  have large : (2:ℝ)^128 ≤ 2^a := pow_le_pow_right₀ (by norm_num) ha
  have hp : 1 < (2:ℕ)^a := one_lt_pow₀ (by decide) (by omega)
  have bound := reciprocal_shell_of_majorant ((701:ℝ)/600) hp hx (fun t h => by
    apply Fleet687.ChebyshevStep.theta_large
    exact large.trans (by exact_mod_cast h))
  have apos : 0<(a:ℝ) := by exact_mod_cast (show 0<a by omega)
  have lp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have coeff : (701:ℝ)/600 ≤ 2*Real.log 2 := by linarith only [Real.log_two_gt_d9]
  push_cast at bound
  rw [mul_add] at bound
  apply bound.trans (add_le_add (le_refl _) ?_)
  rw [Real.log_pow]
  calc
    _ ≤ (2*Real.log 2)*((a:ℝ)*Real.log 2)⁻¹ :=
      mul_le_mul_of_nonneg_right coeff (by positivity)
    _ = _ := by field_simp [apos.ne',lp.ne']

theorem sixth_square_mass (a : ℕ) (ha : 128 ≤ a) :
    (∑ p ∈ (Ioc (2^a) ((2^a)^2)).filter Nat.Prime,(p:ℝ)⁻¹) ≤ 5/6 := by
  have A : 1 ≤ (2:ℕ)^a := by positivity
  have high : (2:ℕ)^a ≤ (2^a)^2 := by nlinarith only [A]
  have estimate := corrected_shell ha high
  have logA : Real.log ((2:ℝ)^a) ≠ 0 := (Real.log_pos
    (one_lt_pow₀ (by norm_num : (1:ℝ)<2) (by omega : a≠0))).ne'
  have ratio : Real.log ((((2:ℕ)^a)^2:ℕ):ℝ)/Real.log ((2:ℝ)^a) = 2 := by
    push_cast
    rw [Real.log_pow]
    field_simp [logA]
  rw [ratio] at estimate
  have ap : (128:ℝ)≤a := by exact_mod_cast ha
  have tiny : (2:ℝ)/a ≤ 2/128 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ap
  linarith only [estimate,tiny,Real.log_two_lt_d9]

private theorem logarithm_ratio_of_scale {a X k l : ℕ} (ha : 2048 ≤ a) (hx : 2^a < X)
    (hk : 0 < k) (scale : X^k ≤ ((2:ℕ)^a)^l) :
    Real.log (X:ℝ)/Real.log ((2:ℝ)^a) ≤ (l:ℝ)/k := by
  have Xpos : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have two : 1 < (2:ℝ)^a := one_lt_pow₀ (by norm_num) (by omega)
  have lpos : 0 < Real.log ((2:ℝ)^a) := Real.log_pos two
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have raised : (X:ℝ)^k ≤ ((2:ℝ)^a)^l := by exact_mod_cast scale
  have compare := Real.log_le_log (pow_pos Xpos _) raised
  rw [Real.log_pow, Real.log_pow] at compare
  exact (div_le_div_iff₀ lpos kp).mpr (by linarith only [compare])

private theorem outer_mass_lemma {a X k l : ℕ} (ha : 2048 ≤ a) (hk : 0<k)
    (scale : X^k ≤ ((2:ℕ)^a)^l) {c : ℝ} (hc : 0≤c)
    (compare : Real.log ((l:ℝ)/k) ≤ c) :
    (∑ p ∈ (Ioc (2^a) X).filter Nat.Prime,(p:ℝ)⁻¹) ≤
      (701/600)*c + 2/2048 := by
  by_cases hi : 2^a < X
  · have estimate := corrected_shell (by omega : 128≤a) hi.le
    have ratio := logarithm_ratio_of_scale ha hi hk scale
    have xpos : (1:ℝ)<X := by
      exact_mod_cast (show 1<X from (one_lt_pow₀ (by decide : 1<(2:ℕ)) (by omega : a≠0)).trans hi)
    have cutoff := Real.log_pos (one_lt_pow₀ (by norm_num : (1:ℝ)<2) (by omega : a≠0))
    have actual := (Real.log_le_log (div_pos (Real.log_pos xpos) cutoff) ratio).trans compare
    exact estimate.trans (add_le_add (mul_le_mul_of_nonneg_left actual (by norm_num))
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast ha)))
  · have empty : Ioc (2^a) X = ∅ := Finset.Ioc_eq_empty (by omega)
    simp only [empty,filter_empty,sum_empty]
    positivity

theorem sixth_outer_middle {a X : ℕ} (ha : 2048 ≤ a) (scale : X^11 ≤ ((2:ℕ)^a)^20) :
    (∑ p ∈ (Ioc (2^a) X).filter Nat.Prime,(p:ℝ)⁻¹) ≤ 71/100 := by
  have upper : (20:ℝ)/11 ≤ (1283/1280)^256 := by norm_num
  have h := Real.log_le_log (by norm_num : 0<(20:ℝ)/11) upper
  rw [Real.log_pow] at h
  have logB := Real.log_le_sub_one_of_pos (by norm_num : 0<(1283:ℝ)/1280)
  have coarse : Real.log ((20:ℝ)/11) ≤ 3/5 := by linarith only [h,logB]
  have estimate := outer_mass_lemma ha (by decide) scale (by norm_num) coarse
  linarith only [estimate]

theorem sixth_outer_large {a X : ℕ} (ha : 2048 ≤ a) (scale : X^3 ≤ ((2:ℕ)^a)^4) :
    (∑ p ∈ (Ioc (2^a) X).filter Nat.Prime,(p:ℝ)⁻¹) ≤ 35/100 := by
  have upper : (4:ℝ)/3 ≤ (25629/25600)^256 := by norm_num
  have h := Real.log_le_log (by norm_num : 0<(4:ℝ)/3) upper
  rw [Real.log_pow] at h
  have logB := Real.log_le_sub_one_of_pos (by norm_num : 0<(25629:ℝ)/25600)
  have coarse : Real.log ((4:ℝ)/3) ≤ 29/100 := by linarith only [h,logB]
  have estimate := outer_mass_lemma ha (by decide) scale (by norm_num) coarse
  linarith only [estimate]

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.sixth_square_mass
#print axioms Fleet687.Bonferroni.sixth_outer_middle
#print axioms Fleet687.Bonferroni.sixth_outer_large
