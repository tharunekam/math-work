import WeightedOriginalFourierSupport
import CubicInverseCore

open scoped BigOperators ComplexConjugate
open Finset Classical OMA.AP4Counting
namespace E138Regularity.PhysicalProbeSampling

/-- Multiplication is a permutation of the physical prime row for c nonzero. -/
private def originalRowScalePerm {K : Type*} [Field K] (c : K) (hc : c≠0) : K ≃ K where
  toFun t := c*t
  invFun t := c⁻¹*t
  left_inv t := by simp [← mul_assoc,hc]
  right_inv t := by simp [← mul_assoc,hc]

/-- Transport of each genuine indexed physical character under row dilation. -/
theorem original_dilated_row_fourier {p : ℕ} [Fact p.Prime]
    (f : ZMod p → ℂ) (c k : ZMod p) (hc : c≠0) :
    fourierCoeff (fun t => f (c*t)) (AddChar.zmodAddEquiv k) =
    fourierCoeff f (AddChar.zmodAddEquiv (k/c)) := by
  have factor (t : ZMod p) : (k/c)*(c*t)=k*t := by field_simp [hc] <;> ring
  unfold fourierCoeff
  apply Fintype.expect_equiv (originalRowScalePerm c hc)
  intro t
  change conj ((AddChar.zmodAddEquiv k) t)*f (c*t)=
    conj ((AddChar.zmodAddEquiv (k/c)) (c*t))*f (c*t)
  rw [zmod_character_eq_standard,zmod_character_eq_standard,factor]

theorem original_dilated_row_spectrum {p : ℕ} [Fact p.Prime]
    (f : ZMod p → ℝ) (c k : ZMod p) (hc : c≠0) :
    originalSpectrum (fun t => f (c*t)) (AddChar.zmodAddEquiv k) =
      originalSpectrum f (AddChar.zmodAddEquiv (k/c)) := by
  unfold originalSpectrum
  exact congrArg Complex.normSq (original_dilated_row_fourier (fun t => (f t:ℂ)) c k hc)

end E138Regularity.PhysicalProbeSampling
