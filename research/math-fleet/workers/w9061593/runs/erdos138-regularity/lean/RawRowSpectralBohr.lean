import CubicInverseCore
import FourDifferenceAffine

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators Pointwise ComplexConjugate
open Classical

noncomputable def rawQuadCorrelation {p:ℕ} [Fact p.Prime] (S:Finset (ZMod p)) :=
  complexCorrelation (complexCorrelation (fun x=>(indicator S x:ℂ)))

theorem raw_quad_spectral_expansion {p:ℕ} [Fact p.Prime] (S:Finset (ZMod p)) (t:ZMod p) :
    (rawQuadCorrelation S t).re=∑ χ:AddChar (ZMod p) ℂ,
      (indicatorSpectrum S χ)^2*(χ t).re := by
  let f:=fun x=>(indicator S x:ℂ)
  have exp:=fourier_expansion (complexCorrelation (complexCorrelation f)) t
  have eq (χ:AddChar (ZMod p) ℂ) :
      fourierCoeff (complexCorrelation (complexCorrelation f)) χ=((indicatorSpectrum S χ)^2:ℝ) := by
    rw [fourierCoeff_correlation_normSq,fourierCoeff_correlation_normSq,Complex.normSq_ofReal]
    simp only [indicatorSpectrum,f,pow_two]
  simp_rw [eq] at exp
  have re:=congrArg Complex.re exp.symm
  simpa only [rawQuadCorrelation,f,Complex.re_sum,Complex.ofReal_mul_re] using re

theorem raw_quad_zero_of_no_witness {p:ℕ} [Fact p.Prime] (S:Finset (ZMod p)) (t:ZMod p)
    (miss:¬∃ w:FiberQuad (S:Set (ZMod p)),w.input=t) : rawQuadCorrelation S t=0 := by
  classical
  let f:=fun x=>(indicator S x:ℂ)
  have zeroDiff (h:ZMod p) (outside:h∉S-S) : complexCorrelation f h=0 := by
    have term (x:ZMod p) : conj (f x)*f (x+h)=0 := by
      by_cases hx:x∈S
      · have hh:x+h∉S := by
          intro xh
          apply outside
          simpa using Finset.sub_mem_sub xh hx
        simp [f,indicator,hh]
      · simp [f,indicator,hx]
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

/-- A dictionary only has to capture the fourth Fourier mass beyond the zero
frequency. All labels still refer to the actual original row indicator. -/
theorem raw_row_weighted_bohr {p:ℕ} [Fact p.Prime] (S:Finset (ZMod p))
    (Λ:Finset (AddChar (ZMod p) ℂ)) (hz:(0:AddChar (ZMod p) ℂ)∈Λ)
    (tail:(∑ χ∈Λᶜ,(indicatorSpectrum S χ)^2)<(density S)^4)
    (t:ZMod p) (phase:∀ χ∈Λ, 0≤(χ t).re) :
    ∃ w:FiberQuad (S:Set (ZMod p)),w.input=t := by
  classical
  let W (χ:AddChar (ZMod p) ℂ):=(indicatorSpectrum S χ)^2
  have f0 : fourierCoeff (fun x=>(indicator S x:ℂ)) (0:AddChar (ZMod p) ℂ)=(density S:ℂ) := by
    simp [fourierCoeff,density,Complex.ofReal_expect]
  have w0:W 0=(density S)^4 := by
    dsimp [W,indicatorSpectrum]
    rw [f0,Complex.normSq_ofReal]
    ring
  have good : W 0 ≤ ∑ χ∈Λ,W χ*(χ t).re := by
    have term : W 0*((0:AddChar (ZMod p) ℂ) t).re ≤ ∑ χ∈Λ,W χ*(χ t).re :=
      Finset.single_le_sum (fun χ hχ=>mul_nonneg (sq_nonneg _) (phase χ hχ)) hz
    simpa using term
  have rest : -(∑ χ∈Λᶜ,W χ)≤∑ χ∈Λᶜ,W χ*(χ t).re := by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro χ _
    have a:=Complex.abs_re_le_norm (χ t)
    rw [χ.norm_apply] at a
    have lower: -1≤(χ t).re := (abs_le.mp a).1
    simpa using mul_le_mul_of_nonneg_left lower (sq_nonneg (indicatorSpectrum S χ))
  have pos:0<(rawQuadCorrelation S t).re := by
    rw [raw_quad_spectral_expansion,←Finset.sum_add_sum_compl Λ]
    change 0<(∑ χ∈Λ,W χ*(χ t).re)+(∑ χ∈Λᶜ,W χ*(χ t).re)
    change (∑ χ∈Λᶜ,W χ)<(density S)^4 at tail
    linarith
  by_contra miss
  rw [raw_quad_zero_of_no_witness S t miss] at pos
  exact (lt_irrefl _ pos)

end E138Regularity.Higher