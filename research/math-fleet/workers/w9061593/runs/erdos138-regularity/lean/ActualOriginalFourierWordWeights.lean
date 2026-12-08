import ScalarPowerRecurrence
import AmbientFiniteFourierObstruction

namespace E138Regularity.Higher
open Finset OMA.PowerRecurrence
open scoped BigOperators

/-- Sum of the original digit indices of one word. Every coefficient
of the m-fold one-coordinate Fourier polynomial occurs before mL. -/
def originalFourierWordIndex (m L : ℕ) (mp : 0<m) (lp : 0<L) (w : Fin m → Fin L) : Fin (m*L) :=
  ⟨∑ j, (w j).val,by
    have h : (∑ j : Fin m, (w j).val)≤∑ _j : Fin m, (L-1) := by
      exact sum_le_sum (fun j _ => Nat.le_pred_of_lt (w j).isLt)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    exact h.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) mp)⟩

noncomputable def originalFourierWordWeight (m L : ℕ) (mp : 0<m) (lp : 0<L) (j : Fin (m*L)) : ℝ :=
  ∑ w : Fin m → Fin L, if originalFourierWordIndex m L mp lp w=j then ((L:ℝ)^m)⁻¹ else 0

theorem original_fourier_word_weight_laws (m L : ℕ) (mp : 0<m) (lp : 0<L) :
    let w := originalFourierWordWeight m L mp lp
    (∀ j, 0≤w j) ∧ (∑ j, w j)=1 ∧ 1≤((m*L:ℕ):ℝ)*∑ j, (w j)^2 := by
  classical
  letI : Nonempty (Fin (m*L)) := ⟨⟨0,Nat.mul_pos mp lp⟩⟩
  intro w
  have pos (j) : 0≤w j := by
    apply sum_nonneg
    intro z _
    split_ifs <;> positivity
  have mass : (∑ j, w j)=1 := by
    change (∑ j, ∑ z : Fin m → Fin L, if originalFourierWordIndex m L mp lp z=j then _ else 0)=1
    rw [sum_comm]
    simp only [Finset.sum_ite_eq,mem_univ,if_true,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_pow]
    exact mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast lp.ne' : (L:ℝ)≠0))
  refine ⟨pos,mass,?_⟩
  simpa only [Fintype.card_fin] using ambient_finite_fourier_collision w mass

theorem actual_original_phase_sum_product {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    recurPhase (∑ j ∈ s, f j)=∏ j ∈ s, recurPhase (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [recurPhase]
  | insert a s ha ih => rw [sum_insert ha,prod_insert ha,recurPhase_add,ih]

/-- The normalized short-character average to its mth power is exactly
the finite Fourier polynomial carrier with the true word probabilities. -/
theorem actual_original_fourier_word_expansion (m L : ℕ) (mp : 0<m) (lp : 0<L) (θ : ℝ) :
    (((L:ℂ)⁻¹)*(∑ i : Fin L, recurPhase ((i.val:ℝ)*θ)))^m=
      ∑ j : Fin (m*L), (originalFourierWordWeight m L mp lp j:ℂ)*recurPhase ((j.val:ℝ)*θ) := by
  classical
  let digit := originalFourierWordIndex m L mp lp
  have phase (z : Fin m → Fin L) :
      (∏ i, recurPhase (((z i).val:ℝ)*θ))=recurPhase (((digit z).val:ℝ)*θ) := by
    rw [←actual_original_phase_sum_product]
    change recurPhase (∑ j, ((z j).val:ℝ)*θ)=recurPhase (((∑ j, (z j).val:ℕ):ℝ)*θ)
    rw [Nat.cast_sum,sum_mul]
  have grouped (j : Fin (m*L)) :
      (originalFourierWordWeight m L mp lp j:ℂ)*recurPhase ((j.val:ℝ)*θ)=
        ∑ z : Fin m → Fin L, if digit z=j then ((L:ℂ)^m)⁻¹*recurPhase ((j.val:ℝ)*θ) else 0 := by
    unfold originalFourierWordWeight
    rw [Complex.ofReal_sum,sum_mul]
    refine sum_congr rfl (fun z _ => ?_)
    by_cases h : digit z=j
    · simp only [digit] at h
      simp [h,digit]
    · simp only [digit] at h
      simp [h,digit]
  simp_rw [grouped]
  rw [sum_comm]
  simp only [Finset.sum_ite_eq,mem_univ,if_true]
  rw [mul_pow,inv_pow,Fintype.sum_pow]
  simp_rw [phase]
  rw [mul_sum]

end E138Regularity.Higher
