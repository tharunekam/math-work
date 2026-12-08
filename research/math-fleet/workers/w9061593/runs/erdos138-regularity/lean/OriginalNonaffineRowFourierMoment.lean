import WeightedOriginalFourierSupport
import PrimeDenseQuadAffine

open scoped BigOperators ComplexConjugate
open Finset Classical OMA.AP4Counting E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- Nontrivial eighth Fourier moment of the membership mask of a physical row. -/
noncomputable def nontrivialRowEighth {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) : ℝ := by
  classical
  exact ∑ χ ∈ (univ : Finset (AddChar (ZMod p) ℂ)).erase 0,
    (originalSpectrum (OMA.AP4Counting.indicator S) χ)^4

/-- The support of the fourfold correlation, together with Parseval, controls
the nontrivial spectrum of the physical domain. This uses its actual quadruples. -/
theorem original_quad_domain_spectral_support {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) :
    (density S)^8 ≤ density (quadDomain S) * ((density S)^8 + nontrivialRowEighth S) := by
  classical
  let y := OMA.AP4Counting.indicator S
  let f : ZMod p → ℂ := fun x => (y x : ℂ)
  let R := complexCorrelation (complexCorrelation f)
  let D := quadDomain S
  have coeff (χ : AddChar (ZMod p) ℂ) :
      fourierCoeff R χ = ((originalSpectrum y χ)^2 : ℝ) := by
    dsimp only [R]
    rw [fourierCoeff_correlation_normSq, fourierCoeff_correlation_normSq, Complex.normSq_ofReal]
    simp only [originalSpectrum, f, pow_two]
  have mean : (𝔼 t, (R t).re) = (density S)^4 := by
    have z : fourierCoeff R (0 : AddChar (ZMod p) ℂ) = 𝔼 t, R t := by simp [fourierCoeff]
    have h := congrArg Complex.re (coeff 0)
    rw [z, Complex.re_expect, Complex.ofReal_re, original_spectrum_zero] at h
    calc
      _ = ((density S)^2)^2 := h
      _ = _ := by ring
  have outside (t : ZMod p) (ht : t∉D) : R t=0 := by
    apply zero_weighted_fourfold_outside_original_support S f
    · intro x hx
      simp [f, y, OMA.AP4Counting.indicator, hx]
    · simpa [D, quadDomain] using ht
  let m := OMA.AP4Counting.indicator D
  have restricted (t : ZMod p) : m t*(R t).re = (R t).re := by
    by_cases ht : t∈D
    · simp [m, OMA.AP4Counting.indicator, ht]
    · simp [outside t ht]
  have mask (t : ZMod p) : (m t)^2=m t := by
    by_cases ht : t∈D <;> simp [m, OMA.AP4Counting.indicator, ht]
  have cs := Finset.expect_mul_sq_le_sq_mul_sq univ m (fun t => (R t).re)
  simp_rw [restricted, mask] at cs
  rw [mean] at cs
  have lower : (density S)^8 ≤ density D*(𝔼 t, Complex.normSq (R t)) := by
    calc
      _ = ((density S)^4)^2 := by ring
      _ ≤ density D*(𝔼 t, (R t).re^2) := cs
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (density_bounds D).1
        apply Finset.expect_le_expect
        intro t _
        rw [Complex.normSq_apply]
        nlinarith only [sq_nonneg (R t).im]
  have spectrum : (𝔼 t, Complex.normSq (R t)) = ∑ χ : AddChar (ZMod p) ℂ, (originalSpectrum y χ)^4 := by
    rw [← fourier_parseval]
    apply sum_congr rfl
    intro χ _
    rw [coeff, Complex.normSq_ofReal]
    ring
  have split : (∑ χ : AddChar (ZMod p) ℂ, (originalSpectrum y χ)^4) =
      (density S)^8 + nontrivialRowEighth S := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : AddChar (ZMod p) ℂ)), original_spectrum_zero]
    change ((density S)^2)^4 + nontrivialRowEighth S = _
    ring
  rw [spectrum, split] at lower
  exact lower

/-- Every sixth-Freiman output that fails scalar affinity on its genuine
domain yields an eighth Fourier moment of at least density^8/3 there. -/
theorem nonaffine_original_row_eighth {p : ℕ} [Fact p.Prime] (hp : 5≤p)
    (S : Finset (ZMod p)) (hS : S.Nonempty) (g : ZMod p → ZMod p)
    (law : IsAddFreimanHom 6 (S : Set (ZMod p)) Set.univ g)
    (bad : ¬ ∃ a b : ZMod p, ∀ x∈S, g x=a*x+b) :
    (density S)^8 ≤ 3*nontrivialRowEighth S := by
  classical
  have count : 3*(quadDomain S).card ≤ 2*p+1 := by
    by_contra! large
    exact bad (scalar_affine_of_large_quad_domain S hS g law large)
  have four : 4*(quadDomain S).card ≤ 3*p := by omega
  have cap : density (quadDomain S) ≤ 3/4 := by
    rw [density_eq_card, ZMod.card, div_le_iff₀ (by exact_mod_cast (Fact.out : p.Prime).pos)]
    have real : 4*((quadDomain S).card:ℝ) ≤ 3*(p:ℝ) := by exact_mod_cast four
    linarith
  have tail : 0≤nontrivialRowEighth S := Finset.sum_nonneg (fun _ _ => by positivity)
  have bounds := mul_le_mul_of_nonneg_right cap (add_nonneg (by positivity : 0≤(density S)^8) tail)
  linarith only [original_quad_domain_spectral_support S, bounds]

end E138Regularity.PhysicalProbeSampling
