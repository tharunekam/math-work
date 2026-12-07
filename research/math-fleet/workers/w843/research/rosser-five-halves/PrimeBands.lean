import FifthShell

namespace Fleet687.Rosser

open Finset

/-- The size-dependent Abel remainder gives the uniform reciprocal mass at all
band indices, including every truncated final band. -/
theorem prime_band_mass {b j X : ℕ} (base : 2500≤b) (idx : 0<j)
    (endpoint : X ≤ (2:ℕ)^((j+1)*b)) :
    (∑ p ∈ (Ioc (2^(j*b)) X).filter Nat.Prime, (p:ℝ)⁻¹) ≤ 139/(125*(j:ℝ)) := by
  let E := (2:ℕ)^((j+1)*b)
  have bpos : 0 < (b:ℝ) := by exact_mod_cast (show 0<b by omega)
  have jpos : 0 < (j:ℝ) := by exact_mod_cast idx
  have logpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have jb : b ≤ j*b := by simpa using Nat.mul_le_mul_right b (show 1≤j by omega)
  have powers : (2:ℕ)^(j*b) ≤ E :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right b (Nat.le_succ j))
  have whole := Fleet687.Bonferroni.fifth_shell_from_ratio (by omega : 128≤j*b) powers
  have ratio : Real.log (E:ℝ) / Real.log ((2:ℝ)^(j*b)) = ((j:ℝ)+1)/j := by
    dsimp [E]
    push_cast
    rw [Real.log_pow,Real.log_pow]
    push_cast
    field_simp [jpos.ne',bpos.ne',logpos.ne'] <;> ring
  rw [ratio] at whole
  have logarithm : Real.log (((j:ℝ)+1)/j) ≤ 1/(j:ℝ) := by
    calc _ ≤ ((j:ℝ)+1)/j-1 := Real.log_le_sub_one_of_pos (by positivity)
         _ = _ := by field_simp [jpos.ne'] <;> ring
  have small : (2:ℝ)/((j:ℝ)*b) ≤ ((1:ℝ)/1250)/j := by
    apply (div_le_div_iff₀ (mul_pos jpos bpos) jpos).mpr
    have large : (2500:ℝ)≤b := by exact_mod_cast base
    nlinarith only [mul_le_mul_of_nonneg_left large jpos.le]
  push_cast at whole
  have subset : (Ioc (2^(j*b)) X).filter Nat.Prime ⊆ (Ioc (2^(j*b)) E).filter Nat.Prime := by
    intro p hp
    obtain ⟨between,prime⟩ := mem_filter.mp hp
    obtain ⟨lo,hi⟩ := mem_Ioc.mp between
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,hi.trans endpoint⟩,prime⟩
  calc
    _ ≤ ∑ p ∈ (Ioc (2^(j*b)) E).filter Nat.Prime, (p:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg subset (fun i _ _ => by positivity)
    _ ≤ _ := whole.trans
      ((add_le_add (mul_le_mul_of_nonneg_left logarithm (by norm_num : 0≤(11112:ℝ)/10000)) small).trans
        (le_of_eq (by field_simp [jpos.ne'] <;> ring)))

end Fleet687.Rosser

#print axioms Fleet687.Rosser.prime_band_mass
