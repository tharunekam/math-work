import AbelShell
import PacketTheta

namespace Fleet687.Bonferroni

open Finset Real

theorem fifth_shell_from_ratio {a X : ℕ} (ha : 128 ≤ a) (hx : 2^a ≤ X) :
    (∑ p ∈ (Ioc (2^a) X).filter Nat.Prime,(p:ℝ)⁻¹) ≤
      (11112/10000)*Real.log (Real.log X/Real.log ((2:ℝ)^a)) + 2/(a:ℝ) := by
  have large : (2:ℝ)^128 ≤ 2^a := pow_le_pow_right₀ (by norm_num) ha
  have hp : 1 < (2:ℕ)^a := one_lt_pow₀ (by decide) (by omega)
  have bound := reciprocal_shell_of_majorant ((11112:ℝ)/10000) hp hx (fun t h => by
    apply Fleet687.ChebyshevStep.theta_packet_large
    exact large.trans (by exact_mod_cast h))
  have apos : 0<(a:ℝ) := by exact_mod_cast (show 0<a by omega)
  have lp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have coeff : (11112:ℝ)/10000 ≤ 2*Real.log 2 := by linarith only [Real.log_two_gt_d9]
  push_cast at bound
  rw [mul_add] at bound
  apply bound.trans (add_le_add (le_refl _) ?_)
  rw [Real.log_pow]
  calc
    _ ≤ (2*Real.log 2)*((a:ℝ)*Real.log 2)⁻¹ :=
      mul_le_mul_of_nonneg_right coeff (by positivity)
    _ = _ := by field_simp [apos.ne',lp.ne']

theorem fifth_square_mass (a : ℕ) (ha : 2048 ≤ a) :
    (∑ p ∈ (Ioc (2^a) ((2^a)^2)).filter Nat.Prime,(p:ℝ)⁻¹) ≤ 193/250 := by
  have A : 1 ≤ (2:ℕ)^a := by positivity
  have high : (2:ℕ)^a ≤ (2^a)^2 := by nlinarith only [A]
  have estimate := fifth_shell_from_ratio (by omega : 128≤a) high
  have logA : Real.log ((2:ℝ)^a) ≠ 0 := (Real.log_pos
    (one_lt_pow₀ (by norm_num : (1:ℝ)<2) (by omega : a≠0))).ne'
  have ratio : Real.log ((((2:ℕ)^a)^2:ℕ):ℝ)/Real.log ((2:ℝ)^a) = 2 := by
    push_cast
    rw [Real.log_pow]
    field_simp [logA]
  rw [ratio] at estimate
  have ap : (2048:ℝ)≤a := by exact_mod_cast ha
  have tiny : (2:ℝ)/a ≤ 2/2048 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ap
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

theorem fifth_outer_from_log {a X k l : ℕ} (ha : 1048576 ≤ a) (hk : 0<k)
    (scale : X^k ≤ ((2:ℕ)^a)^l) {c : ℝ} (hc : 0≤c)
    (compare : Real.log ((l:ℝ)/k) ≤ c) :
    (∑ p ∈ (Ioc (2^a) X).filter Nat.Prime,(p:ℝ)⁻¹) ≤
      (11112/10000)*c + 2/1048576 := by
  by_cases hi : 2^a < X
  · have estimate := fifth_shell_from_ratio (by omega : 128≤a) hi.le
    have ratio := logarithm_ratio_of_scale (by omega : 2048≤a) hi hk scale
    have xpos : (1:ℝ)<X := by
      exact_mod_cast (show 1<X from (one_lt_pow₀ (by decide : 1<(2:ℕ)) (by omega : a≠0)).trans hi)
    have cutoff := Real.log_pos (one_lt_pow₀ (by norm_num : (1:ℝ)<2) (by omega : a≠0))
    have actual := (Real.log_le_log (div_pos (Real.log_pos xpos) cutoff) ratio).trans compare
    exact estimate.trans (add_le_add (mul_le_mul_of_nonneg_left actual (by norm_num))
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast ha)))
  · have empty : Ioc (2^a) X = ∅ := Finset.Ioc_eq_empty (by omega)
    simp only [empty,filter_empty,sum_empty]
    positivity

theorem fifth_outer_second {a X : ℕ} (ha : 1048576 ≤ a) (scale : X^5 ≤ ((2:ℕ)^a)^8) :
    (∑ p ∈ (Ioc (2^a) X).filter Nat.Prime,(p:ℝ)⁻¹) ≤ 53/100 := by
  have cmp : (8:ℝ)/5 ≤ (1+(472:ℝ)/(1000*256))^256 := by norm_num
  have h := Real.log_le_log (by norm_num : 0<(8:ℝ)/5) cmp
  rw [Real.log_pow] at h
  have base := Real.log_le_sub_one_of_pos (by norm_num : 0<(1+(472:ℝ)/(1000*256)))
  have coarse : Real.log ((8:ℝ)/5) ≤ 472/1000 := by linarith only [h,base]
  have estimate := fifth_outer_from_log ha (by decide) scale (by norm_num) coarse
  linarith only [estimate]

theorem fifth_outer_third {a X : ℕ} (ha : 1048576 ≤ a) (scale : X^3 ≤ ((2:ℕ)^a)^4) :
    (∑ p ∈ (Ioc (2^a) X).filter Nat.Prime,(p:ℝ)⁻¹) ≤ 33/100 := by
  have cmp : (4:ℝ)/3 ≤ (1+(289:ℝ)/(1000*256))^256 := by norm_num
  have h := Real.log_le_log (by norm_num : 0<(4:ℝ)/3) cmp
  rw [Real.log_pow] at h
  have base := Real.log_le_sub_one_of_pos (by norm_num : 0<(1+(289:ℝ)/(1000*256)))
  have coarse : Real.log ((4:ℝ)/3) ≤ 289/1000 := by linarith only [h,base]
  have estimate := fifth_outer_from_log ha (by decide) scale (by norm_num) coarse
  linarith only [estimate]

theorem fifth_outer_fourth {a X : ℕ} (ha : 1048576 ≤ a) (scale : X^43 ≤ ((2:ℕ)^a)^50) :
    (∑ p ∈ (Ioc (2^a) X).filter Nat.Prime,(p:ℝ)⁻¹) ≤ 18/100 := by
  have cmp : (50:ℝ)/43 ≤ (1+(152:ℝ)/(1000*256))^256 := by norm_num
  have h := Real.log_le_log (by norm_num : 0<(50:ℝ)/43) cmp
  rw [Real.log_pow] at h
  have base := Real.log_le_sub_one_of_pos (by norm_num : 0<(1+(152:ℝ)/(1000*256)))
  have coarse : Real.log ((50:ℝ)/43) ≤ 152/1000 := by linarith only [h,base]
  have estimate := fifth_outer_from_log ha (by decide) scale (by norm_num) coarse
  linarith only [estimate]

theorem fifth_outer_fifth {a X : ℕ} (ha : 1048576 ≤ a) (scale : X^183 ≤ ((2:ℕ)^a)^200) :
    (∑ p ∈ (Ioc (2^a) X).filter Nat.Prime,(p:ℝ)⁻¹) ≤ 11/100 := by
  have cmp : (200:ℝ)/183 ≤ (1+(9:ℝ)/(100*256))^256 := by norm_num
  have h := Real.log_le_log (by norm_num : 0<(200:ℝ)/183) cmp
  rw [Real.log_pow] at h
  have base := Real.log_le_sub_one_of_pos (by norm_num : 0<(1+(9:ℝ)/(100*256)))
  have coarse : Real.log ((200:ℝ)/183) ≤ 9/100 := by linarith only [h,base]
  have estimate := fifth_outer_from_log ha (by decide) scale (by norm_num) coarse
  linarith only [estimate]

theorem fifth_outer_last {a X : ℕ} (ha : 1048576 ≤ a) (scale : X^39 ≤ ((2:ℕ)^a)^40) :
    (∑ p ∈ (Ioc (2^a) X).filter Nat.Prime,(p:ℝ)⁻¹) ≤ 29/1000 := by
  have coarse : Real.log ((40:ℝ)/39) ≤ 1/39 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0<(40:ℝ)/39)]
  have estimate := fifth_outer_from_log ha (by decide) scale (by norm_num) coarse
  linarith only [estimate]

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.fifth_shell_from_ratio
#print axioms Fleet687.Bonferroni.fifth_outer_from_log
#print axioms Fleet687.Bonferroni.fifth_square_mass
#print axioms Fleet687.Bonferroni.fifth_outer_second
#print axioms Fleet687.Bonferroni.fifth_outer_third
#print axioms Fleet687.Bonferroni.fifth_outer_fourth
#print axioms Fleet687.Bonferroni.fifth_outer_fifth
#print axioms Fleet687.Bonferroni.fifth_outer_last
