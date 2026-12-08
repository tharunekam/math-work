import CubicInverseCore
import FourDifferenceAffine

open scoped BigOperators Pointwise ComplexConjugate
open Finset Classical OMA.AP4Counting E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- Squared magnitude of the physical Fourier coefficient of a genuine row weight. -/
noncomputable def originalSpectrum {G : Type*} [Fintype G] [AddCommGroup G]
    (y : G → ℝ) (χ : AddChar G ℂ) : ℝ := Complex.normSq (fourierCoeff (fun z => (y z:ℂ)) χ)

theorem original_correlation_fourier {G : Type*} [Fintype G] [AddCommGroup G]
    (y : G → ℝ) (t : G) :
    (complexCorrelation (complexCorrelation (fun z => (y z:ℂ))) t).re =
      ∑ χ : AddChar G ℂ, (originalSpectrum y χ)^2*(χ t).re := by
  let f := fun x => (y x:ℂ)
  have e := fourier_expansion (complexCorrelation (complexCorrelation f)) t
  have coeff (χ : AddChar G ℂ) :
      fourierCoeff (complexCorrelation (complexCorrelation f)) χ=((originalSpectrum y χ)^2:ℝ) := by
    rw [fourierCoeff_correlation_normSq,fourierCoeff_correlation_normSq,Complex.normSq_ofReal]
    simp only [originalSpectrum,f,pow_two]
  simp_rw [coeff] at e
  have re := congrArg Complex.re e.symm
  simpa only [f,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using re

/-- A weighted fourfold correlation vanishes unless its shift has an actual
four-point representation in the support. No lower bound on an atom is used. -/
theorem zero_weighted_fourfold_outside_original_support {p : ℕ} [Fact p.Prime]
    (S : Finset (ZMod p)) (f : ZMod p → ℂ) (zero : ∀ x, x ∉ S → f x=0)
    (t : ZMod p) (miss : ¬∃ w : FiberQuad (S : Set (ZMod p)), w.input=t) :
    complexCorrelation (complexCorrelation f) t=0 := by
  classical
  have zeroDiff (h:ZMod p) (outside:h∉S-S) : complexCorrelation f h=0 := by
    have term (x:ZMod p) : conj (f x)*f (x+h)=0 := by
      by_cases hx:x∈S
      · have hh:x+h∉S := by
          intro xh
          apply outside
          simpa using Finset.sub_mem_sub xh hx
        simp [zero _ hh]
      · simp [zero _ hx]
    unfold complexCorrelation
    simp_rw [term]
    simp
  have outer (h:ZMod p) :
      conj (complexCorrelation f h)*complexCorrelation f (h+t)=0 := by
    by_cases h0:h∈S-S
    · have hh:h+t∉S-S := by
        intro h1
        obtain ⟨a,ha,b,hb,ab⟩:=Finset.mem_sub.mp h0
        obtain ⟨c,hc,d,hd,cd⟩:=Finset.mem_sub.mp h1
        let w:FiberQuad (S:Set (ZMod p)):=⟨⟨c,hc⟩,⟨b,hb⟩,⟨d,hd⟩,⟨a,ha⟩⟩
        apply miss
        refine ⟨w,?_⟩
        calc
          w.input=(c-d)-(a-b) := by dsimp [w,FiberQuad.input];abel
          _ = t := by rw [cd,ab];abel
      rw [zeroDiff (h+t) hh,mul_zero]
    · rw [zeroDiff h h0];simp
  change (𝔼 h:ZMod p,conj (complexCorrelation f h)*complexCorrelation f (h+t))=0
  simp_rw [outer]
  simp

theorem original_spectrum_parseval_bound {G : Type*} [Fintype G] [AddCommGroup G]
    (y : G → ℝ) (cap : ∀ x, 0 ≤ y x ∧ y x ≤ 1) :
    (∑ χ : AddChar G ℂ, originalSpectrum y χ) ≤ 𝔼 x, y x := by
  unfold originalSpectrum
  rw [fourier_parseval]
  apply expect_le_expect
  intro x _
  rw [Complex.normSq_ofReal]
  simpa only [mul_one] using (mul_le_mul_of_nonneg_left (cap x).2 (cap x).1)

theorem original_spectrum_zero {G : Type*} [Fintype G] [AddCommGroup G] (y : G → ℝ) :
    originalSpectrum y 0=(𝔼 x, y x)^2 := by
  have z : OMA.AP4Counting.fourierCoeff (fun x => (y x:ℂ)) (0 : AddChar G ℂ)=((𝔼 x, y x):ℝ) := by
    simp [OMA.AP4Counting.fourierCoeff,Complex.ofReal_expect]
  rw [originalSpectrum,z,Complex.normSq_ofReal,pow_two]

end E138Regularity.PhysicalProbeSampling
