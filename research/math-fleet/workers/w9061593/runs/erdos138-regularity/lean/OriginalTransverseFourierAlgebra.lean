import CubicInverseCore

open scoped BigOperators ComplexConjugate
open Finset Classical OMA.AP4Counting

namespace E138Regularity.PhysicalProbeSampling

noncomputable def physicalFourierAlgebra {G : Type*} [Fintype G] [AddCommGroup G]
    (f : G → ℂ) : ℝ := ∑ χ : AddChar G ℂ, ‖fourierCoeff f χ‖

/-- Repeated frequencies may be represented by distinct original hidden
configurations. Their combined Fourier mass is bounded without enforcing
an arbitrary choice of one representative configuration. -/
theorem algebra_of_original_character_mixture {G J : Type*} [Fintype G] [AddCommGroup G]
    [Fintype J] (c : J → ℂ) (mode : J → AddChar G ℂ) (f : G → ℂ)
    (expansion : ∀ x, f x=∑ j, c j*mode j x) :
    physicalFourierAlgebra f ≤ ∑ j, ‖c j‖ := by
  classical
  have eq : f=(fun x => ∑ j, c j*mode j x) := funext expansion
  have freq (χ : AddChar G ℂ) : fourierCoeff f χ=∑ j, if mode j=χ then c j else 0 := by
    rw [eq,fourierCoeff_sum]
    apply sum_congr rfl
    intro j _
    rw [fourierCoeff_mul,fourierCoeff_char]
    by_cases same : mode j=χ
    · subst χ
      simp
    · simp [same,Ne.symm same]
  unfold physicalFourierAlgebra
  calc
    _ ≤ ∑ χ : AddChar G ℂ, ∑ j, ‖if mode j=χ then c j else 0‖ := by
      apply sum_le_sum
      intro χ _
      rw [freq]
      exact norm_sum_le _ _
    _ = ∑ j, ∑ χ : AddChar G ℂ, ‖if mode j=χ then c j else 0‖ := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro j _
      simp [apply_ite]

theorem original_fourier_algebra_product {G : Type*} [Fintype G] [AddCommGroup G]
    (f g : G → ℂ) :
    physicalFourierAlgebra (fun x => f x*g x) ≤ physicalFourierAlgebra f*physicalFourierAlgebra g := by
  classical
  let X := AddChar G ℂ
  let c (s : X × X) := fourierCoeff f s.1*fourierCoeff g s.2
  let h (s : X × X) := s.1+s.2
  have reindex (x : G) : f x*g x=∑ s : X × X, c s*h s x := by
    rw [←fourier_expansion f x,←fourier_expansion g x,Fintype.sum_prod_type]
    rw [sum_mul]
    apply sum_congr rfl
    intro χ _
    rw [mul_sum]
    apply sum_congr rfl
    intro ψ _
    dsimp only [h,c]
    rw [AddChar.add_apply]
    ring
  apply (algebra_of_original_character_mixture c h _ reindex).trans_eq
  rw [Fintype.sum_prod_type]
  simp only [c,norm_mul,←mul_sum,←sum_mul,physicalFourierAlgebra]
  apply congrArg₂ (·*·)
  all_goals
    apply Finset.sum_congr
    · ext χ; constructor <;> intro _ <;> exact Finset.mem_univ _
    · intro χ _; rfl

theorem original_fourier_algebra_conj {G : Type*} [Fintype G] [AddCommGroup G]
    (f : G → ℂ) : physicalFourierAlgebra (fun x => conj (f x)) ≤ physicalFourierAlgebra f := by
  classical
  let c (χ : AddChar G ℂ) := conj (fourierCoeff f χ)
  let mode (χ : AddChar G ℂ) := -χ
  have exp (x : G) : conj (f x)=∑ χ, c χ*mode χ x := by
    rw [←fourier_expansion f x,map_sum]
    apply sum_congr rfl
    intro χ _
    simp only [map_mul,c,mode,AddChar.neg_apply,AddChar.map_neg_eq_conj]
  apply (algebra_of_original_character_mixture c mode _ exp).trans_eq
  simp only [c,Complex.norm_conj,physicalFourierAlgebra]

/-- Along one genuine physical axis a fixed-height output character is an
autocorrelation. Bounded original vertex weights give Fourier algebra norm ≤1. -/
theorem original_autocorrelation_fourier_algebra {G : Type*} [Fintype G] [AddCommGroup G]
    (f : G → ℂ) (cap : ∀ x, ‖f x‖ ≤ 1) : physicalFourierAlgebra (complexCorrelation f) ≤ 1 := by
  classical
  unfold physicalFourierAlgebra
  simp only [fourierCoeff_correlation_normSq,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Complex.normSq_nonneg _)]
  exact fourier_mass_le_one f cap

theorem original_fourier_algebra_expect {G J : Type*} [Fintype G] [AddCommGroup G]
    [Fintype J] (f : J → G → ℂ) :
    physicalFourierAlgebra (fun x => 𝔼 j : J, f j x) ≤ 𝔼 j : J, physicalFourierAlgebra (f j) := by
  classical
  unfold physicalFourierAlgebra
  simp only [fourierCoeff_expect,Finset.expect_sum_comm]
  exact sum_le_sum (fun χ _ => complex_norm_expect_le (fun j => fourierCoeff (f j) χ))

theorem original_fourier_algebra_one {G : Type*} [Fintype G] [AddCommGroup G] :
    physicalFourierAlgebra (fun _ : G => (1:ℂ)) = 1 := by
  classical
  have coeff (χ : AddChar G ℂ) : fourierCoeff (fun _ : G => (1:ℂ)) χ =
      if χ=0 then 1 else 0 := fourierCoeff_char χ 0
  unfold physicalFourierAlgebra
  calc
    _ = ∑ χ : AddChar G ℂ, if χ=0 then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro χ _
      rw [coeff]
      by_cases zero : χ=0 <;> simp [zero]
    _ = 1 := by simp

theorem original_fourier_algebra_finprod {G J : Type*} [Fintype G] [AddCommGroup G]
    (S : Finset J) (f : J → G → ℂ) (cap : ∀ j ∈ S, physicalFourierAlgebra (f j) ≤ 1) :
    physicalFourierAlgebra (fun x => ∏ j ∈ S, f j x) ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [original_fourier_algebra_one]
  | @insert j S hj ih =>
    simp only [prod_insert hj]
    calc
      _ ≤ physicalFourierAlgebra (f j) * physicalFourierAlgebra (fun x => ∏ k ∈ S, f k x) :=
        original_fourier_algebra_product _ _
      _ ≤ 1*1 := mul_le_mul (cap j (mem_insert_self _ _))
        (ih (fun k hk => cap k (mem_insert_of_mem hk)))
        (sum_nonneg (fun _ _ => norm_nonneg _)) zero_le_one
      _ = 1 := one_mul 1

end E138Regularity.PhysicalProbeSampling
