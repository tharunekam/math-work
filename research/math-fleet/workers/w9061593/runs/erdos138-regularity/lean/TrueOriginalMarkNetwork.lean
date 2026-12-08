import TrueTransverseMarkCharacter

open scoped BigOperators
open Finset Classical OMA.AP4Counting E138Regularity.OriginalMixedMark

namespace E138Regularity.PhysicalProbeSampling

theorem original_fourier_algebra_linear_combination {G C : Type*} [Fintype G] [AddCommGroup G] [Fintype C]
    (a : C → ℂ) (f : C → G → ℂ) :
    physicalFourierAlgebra (fun x => ∑ k, a k*f k x) ≤ ∑ k, ‖a k‖*physicalFourierAlgebra (f k) := by
  classical
  unfold physicalFourierAlgebra
  simp only [fourierCoeff_sum,fourierCoeff_mul]
  calc
    _ ≤ ∑ χ : AddChar G ℂ, ∑ k, ‖a k*fourierCoeff (f k) χ‖ :=
      sum_le_sum (fun χ _ => norm_sum_le _ _)
    _ = _ := by rw [sum_comm]; simp only [norm_mul,←mul_sum]

private theorem joint_mark_character {J V : Type*} [Fintype J] [DecidableEq J] [AddCommGroup V]
    (χ : AddChar (J → V) ℂ) (v : J → V) :
    χ v=∏ j : J, (χ.compAddMonoidHom (AddMonoidHom.single (fun _ : J => V) j)) (v j) := by
  classical
  have eq (S : Finset J) : χ (∑ j ∈ S, Pi.single j (v j))=
      ∏ j ∈ S, (χ.compAddMonoidHom (AddMonoidHom.single (fun _ : J => V) j)) (v j) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih => simp [hj,AddChar.map_add_eq_mul,ih]
  simpa only [Finset.univ_sum_single] using eq univ

/-- Independent genuine rectangular marks at any finite list of specified
physical heights can be coupled by an arbitrary Fourier-algebra test on
their output tuple. Testing does not increase transverse Fourier mass. -/
theorem original_mark_network_inequality {G Z V J : Type*} [Fintype G] [AddCommGroup G]
    [AddCommGroup Z] [Fintype V] [AddCommGroup V] [Fintype J] {m : ℕ}
    (A : Finset ((Fin m → G) × Z)) (F : (Fin m → G) → Z → V)
    (h : Fin m → G) (i : Fin m) (z : J → Z) (B : (J → V) → ℂ) :
    physicalFourierAlgebra (fun b => ∑ v : J → V, (∏ j,
      (originalMarkWeight A F (Function.update h i b) (z j,v j):ℂ))*B v) ≤ physicalFourierAlgebra B := by
  classical
  let μ (b : G) (j : J) (v : V) : ℂ := originalMarkWeight A F (Function.update h i b) (z j,v)
  let atom (χ : AddChar (J → V) ℂ) (j : J) := χ.compAddMonoidHom (AddMonoidHom.single (fun _ : J => V) j)
  let mode (χ : AddChar (J → V) ℂ) (j : J) (b : G) := ∑ v : V, μ b j v*atom χ j v
  let test (χ : AddChar (J → V) ℂ) (b : G) := ∏ j : J, mode χ j b
  have factor (b : G) (χ : AddChar (J → V) ℂ) :
      (∑ v : J → V, (∏ j, μ b j (v j))*χ v)=test χ b := by
    simp_rw [joint_mark_character χ]
    simp only [←prod_mul_distrib]
    exact (Fintype.prod_sum (fun j v => μ b j v*atom χ j v)).symm
  have expan (b : G) : (∑ v : J → V, (∏ j, μ b j (v j))*B v)=
      ∑ χ : AddChar (J → V) ℂ, fourierCoeff B χ*test χ b := by
    calc
      _ = ∑ v : J → V, ∑ χ : AddChar (J → V) ℂ, fourierCoeff B χ*((∏ j, μ b j (v j))*χ v) := by
        apply sum_congr rfl
        intro v _
        rw [←fourier_expansion B v,mul_sum]
        apply sum_congr rfl
        intro χ _
        ring
      _ = _ := by rw [sum_comm]; simp only [←mul_sum,factor]
  have bound (χ : AddChar (J → V) ℂ) : physicalFourierAlgebra (test χ) ≤ 1 :=
    original_fourier_algebra_finprod univ (mode χ)
      (fun j _ => original_mark_character_transverse A F h i (z j) (atom χ j))
  change physicalFourierAlgebra (fun b => ∑ v : J → V, (∏ j, μ b j (v j))*B v) ≤ _
  simp_rw [expan]
  apply (original_fourier_algebra_linear_combination (fourierCoeff B) test).trans
  unfold physicalFourierAlgebra
  exact sum_le_sum (fun χ _ => by simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (bound χ) (norm_nonneg (fourierCoeff B χ)))

end E138Regularity.PhysicalProbeSampling
