import OriginalTransverseFourierAlgebra
import RawRectangleProductProperty

open scoped BigOperators ComplexConjugate
open Finset Classical OMA.AP4Counting E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- Physical Fourier inversion moves a bounded transverse test to the
dual graph coefficients. The bound permits arbitrary complex coefficients. -/
theorem transverse_pairing_bound {G : Type*} [Fintype G] [AddCommGroup G] (f g : G → ℂ) :
    ‖𝔼 x : G, f x*g x‖ ≤ ∑ χ : AddChar G ℂ, ‖fourierCoeff f χ‖*‖fourierCoeff g (-χ)‖ := by
  classical
  have point (x : G) : f x*g x=∑ χ : AddChar G ℂ, fourierCoeff f χ*(χ x*g x) := by
    rw [←fourier_expansion f x,sum_mul]
    apply sum_congr rfl
    intro χ _
    ring
  have coeff (χ : AddChar G ℂ) : (𝔼 x : G, χ x*g x)=fourierCoeff g (-χ) := by
    simp only [OMA.AP4Counting.fourierCoeff,AddChar.neg_apply,AddChar.map_neg_eq_conj,Complex.conj_conj]
  simp_rw [point]
  rw [expect_sum_comm]
  simp_rw [←mul_expect,coeff]
  simpa only [norm_mul] using norm_sum_le univ (fun χ : AddChar G ℂ => fourierCoeff f χ*fourierCoeff g (-χ))

/-- A direction-indexed family of unit Fourier algebra tests controls the
complete fourth moment of the corresponding weighted graph. -/
theorem transverse_family_fourth_moment {G T : Type*} [Fintype G] [AddCommGroup G] [Fintype T] [Nonempty T]
    (f g : T → G → ℂ) (cap : ∀ t, physicalFourierAlgebra (f t) ≤ 1) :
    ‖𝔼 t : T, 𝔼 x : G, f t x*g t x‖^4 ≤ 𝔼 t : T, ∑ χ : AddChar G ℂ, ‖fourierCoeff (g t) χ‖^4 := by
  classical
  let w (t : T) (χ : AddChar G ℂ) := ‖fourierCoeff (f t) χ‖
  let v (t : T) (χ : AddChar G ℂ) := ‖fourierCoeff (g t) (-χ)‖
  have pair : ‖𝔼 t : T, 𝔼 x : G, f t x*g t x‖ ≤ 𝔼 t : T, ∑ χ, w t χ*v t χ :=
    (complex_norm_expect_le _).trans (expect_le_expect (s:=univ) (fun t _ => transverse_pairing_bound (f t) (g t)))
  have fourth := (pow_le_pow_left₀ (norm_nonneg _) pair 4).trans
    (subprobability_fourth_moment w v (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _) cap)
  apply fourth.trans_eq
  apply expect_congr rfl
  intro t _
  exact Equiv.sum_comp (Equiv.neg (AddChar G ℂ)) (fun χ => ‖fourierCoeff (g t) χ‖^4)

end E138Regularity.PhysicalProbeSampling
