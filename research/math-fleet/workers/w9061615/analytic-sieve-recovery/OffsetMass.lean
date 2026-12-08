import FifthMoments

/-! Control reciprocal prime sums and moment loss on offset dyadic shells. -/

namespace Fleet687.Bonferroni

open Finset Nat

set_option exponentiation.threshold 1000 in
theorem offset_outer_mass {a X : ℕ} (ha : 1048576≤a) (sc : X^19 ≤ ((2:ℕ)^a)^30) :
    (∑ p ∈ (Ioc (2^a) X).filter Nat.Prime,(p:ℝ)⁻¹) ≤ 51/100 := by
  have cmp : (30:ℝ)/19 ≤ (1+(457:ℝ)/1000000)^1000 := by norm_num
  have h := Real.log_le_log (by norm_num : 0<(30:ℝ)/19) cmp
  rw [Real.log_pow] at h
  have base := Real.log_le_sub_one_of_pos (by norm_num : 0 < 1+(457:ℝ)/1000000)
  have coarse : Real.log ((30:ℝ)/19) ≤ 457/1000 := by linarith only [h,base]
  have estimate := fifth_outer_from_log ha (by decide) sc (by norm_num) coarse
  linarith only [estimate]

theorem offset_square_mass (a : ℕ) (ha : 162≤a) :
    (∑ p ∈ (Ioc (2^a) ((2^a)^2)).filter Nat.Prime,(p:ℝ)⁻¹) ≤ 4/5 := by
  have one : 1 ≤ (2:ℕ)^a := by positivity
  have bigger : (2:ℕ)^a ≤ (2^a)^2 := by nlinarith only [one]
  have estimate := fifth_shell_from_ratio (by omega : 128≤a) bigger
  have nz : Real.log ((2:ℝ)^a) ≠ 0 := (Real.log_pos
    (one_lt_pow₀ (by norm_num : (1:ℝ)<2) (by omega : a≠0))).ne'
  have ratio : Real.log ((((2:ℕ)^a)^2:ℕ):ℝ)/Real.log ((2:ℝ)^a) = 2 := by
    push_cast
    rw [Real.log_pow]
    field_simp [nz]
  rw [ratio] at estimate
  have ar : (162:ℝ)≤a := by exact_mod_cast ha
  have correction : (2:ℝ)/a ≤ 2/162 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ar
  linarith only [estimate,correction,Real.log_two_lt_d9]

private theorem two_pow_le_factorial (n : ℕ) : 2^n ≤ (n+1).factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, Nat.factorial_succ]
    calc (2:ℕ)^n*2 ≤ (n+1).factorial*(n+2) := Nat.mul_le_mul ih (by omega)
         _ = _ := Nat.mul_comm ..

theorem offset_rank_loss (P : Finset ℕ) (k : ℕ)
    (budget : (∑ p ∈ P,(p:ℝ)⁻¹)≤4/5) :
    let v := fun p:ℕ => (p:ℝ)⁻¹
    1/5 ≤ blockTrunc P v (2*k) ∧
      (blockTrunc P v (2*k)-blockTrunc P v (2*k+1))/blockTrunc P v (2*k)
        ≤ 10*((2:ℝ)/5)^(2*k+1) := by
  let v := fun p:ℕ => (p:ℝ)⁻¹
  let S := ∑ p ∈ P,v p
  let gap := blockTrunc P v (2*k)-blockTrunc P v (2*k+1)
  have nonneg (p : ℕ) : 0≤v p := by dsimp [v]; positivity
  have bounded (p : ℕ) (_ : p∈P) : 0≤v p ∧ v p≤1 := reciprocal_unit_interval p
  have lo := (block_trunc_envelopes P v bounded 0).1
  have hi := (block_trunc_envelopes P v bounded k).2
  have compare : blockTrunc P v 1 ≤ blockTrunc P v (2*k) := lo.trans hi
  rw [(trunc_one_two_exact P v).1] at compare
  have positive : 1/5 ≤ blockTrunc P v (2*k) := by
    change 1/5 ≤ blockTrunc P v (2*k)
    have mass : S≤4/5 := budget
    change 1-S ≤ _ at compare
    linarith only [compare,mass]
  have gap_nonneg : 0≤gap := by
    dsimp only [gap]
    rw [block_trunc_gap]
    exact sum_nonneg fun T _ => prod_nonneg fun p _ => nonneg p
  have factorial : (((2*k+1).factorial:ℕ):ℝ)*gap ≤ S^(2*k+1) := by
    dsimp only [gap]
    rw [block_trunc_gap]
    exact factorial_rankMass P v nonneg _
  have threshold : (2:ℝ)^(2*k) ≤ ((2*k+1).factorial:ℝ) := by
    exact_mod_cast two_pow_le_factorial (2*k)
  have power := (mul_le_mul_of_nonneg_right threshold gap_nonneg).trans factorial
  have mass : S≤4/5 := budget
  have upper := power.trans (pow_le_pow_left₀ (sum_nonneg fun p _ => nonneg p) mass (2*k+1))
  have ratio : (2:ℝ)^(2*k)*(2*(2/5)^(2*k+1)) = (4/5)^(2*k+1) := by
    calc _ = 2^(2*k+1)*(2/5)^(2*k+1) := by rw [pow_succ (2:ℝ)]; ring
         _ = _ := by rw [←mul_pow]; norm_num
  rw [←ratio] at upper
  have short : gap ≤ 2*((2:ℝ)/5)^(2*k+1) := by
    by_contra! bad
    exact (not_lt_of_ge upper) (mul_lt_mul_of_pos_left bad (by positivity : 0<(2:ℝ)^(2*k)))
  refine ⟨positive,(div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/5) positive)).mpr ?_⟩
  calc gap ≤ 2*((2:ℝ)/5)^(2*k+1) := short
       _ = (10*((2:ℝ)/5)^(2*k+1))*(1/5) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left positive (by positivity)

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.offset_outer_mass
#print axioms Fleet687.Bonferroni.offset_square_mass
#print axioms Fleet687.Bonferroni.offset_rank_loss
