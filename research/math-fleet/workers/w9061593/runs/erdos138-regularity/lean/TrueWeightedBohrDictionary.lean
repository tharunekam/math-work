import WeightedOriginalFourierSupport

open scoped BigOperators Pointwise ComplexConjugate
open Finset Classical OMA.AP4Counting E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- The physically large spectrum of the genuine observed Freiman subweight.
The threshold is in squared Fourier magnitude, so all estimates are rational
polynomials in the mass. -/
noncomputable def originalHeavyChars {G : Type*} [Fintype G] [AddCommGroup G]
    (y : G → ℝ) (a : ℝ) : Finset (AddChar G ℂ) :=
  univ.filter (fun χ => a^3/256 ≤ originalSpectrum y χ)

theorem true_weighted_bohr_dictionary {p : ℕ} [Fact p.Prime] (y : ZMod p → ℝ)
    (cap : ∀ x, 0 ≤ y x ∧ y x ≤ 1) {a : ℝ} (ap : 0 < a) (a1 : a ≤ 1)
    (mean : (𝔼 x, y x)=a) :
    let Λ := originalHeavyChars y a
    (Λ.card:ℝ)*a^2 ≤ 256 ∧ (0 : AddChar (ZMod p) ℂ) ∈ Λ ∧
      (∑ χ ∈ Λᶜ, (originalSpectrum y χ)^2) < a^4 := by
  classical
  intro Λ
  let z := originalSpectrum y
  have zp (χ : AddChar (ZMod p) ℂ) : 0 ≤ z χ := Complex.normSq_nonneg _
  have total : (∑ χ, z χ) ≤ a := (original_spectrum_parseval_bound y cap).trans_eq mean
  have sub (T : Finset (AddChar (ZMod p) ℂ)) : (∑ χ ∈ T, z χ) ≤ a :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun χ _ _ => zp χ)).trans total
  have sumH : (Λ.card:ℝ)*(a^3/256) ≤ a := by
    calc
      _ = ∑ _χ ∈ Λ, a^3/256 := by simp
      _ ≤ ∑ χ ∈ Λ, z χ := sum_le_sum (fun χ hh => (mem_filter.mp hh).2)
      _ ≤ a := sub Λ
  have sz : (Λ.card:ℝ)*a^2 ≤ 256 := by
    apply (mul_le_mul_iff_left₀ ap).mp
    nlinarith only [sumH]
  have zero : z 0=a^2 := by simpa only [z,mean] using original_spectrum_zero y
  have a3 : a^3 ≤ a^2 := by
    simpa only [pow_succ,mul_one] using mul_le_mul_of_nonneg_left a1 (sq_nonneg a)
  have within : (0 : AddChar (ZMod p) ℂ) ∈ Λ := mem_filter.mpr ⟨mem_univ _,by
    change a^3/256 ≤ z 0
    rw [zero]
    nlinarith only [a3,sq_nonneg a]⟩
  refine ⟨sz,within,?_⟩
  calc
    _ ≤ ∑ χ ∈ Λᶜ, (a^3/256)*z χ := by
      apply sum_le_sum
      intro χ hχ
      have nh := mem_compl.mp hχ
      have weak : z χ ≤ a^3/256 := le_of_not_ge (fun h => nh (mem_filter.mpr ⟨mem_univ _,h⟩))
      exact (by simpa only [pow_two] using mul_le_mul_of_nonneg_right weak (zp χ))
    _ = (a^3/256)*(∑ χ ∈ Λᶜ, z χ) := (mul_sum _ _ _).symm
    _ ≤ (a^3/256)*a := mul_le_mul_of_nonneg_left (sub _) (by positivity)
    _ < a^4 := by nlinarith only [pow_pos ap 4]

/-- A simultaneous positive-phase comparison at all genuinely heavy
characters gives a witnessed second difference of the actual physical graph. -/
theorem genuine_weighted_bohr_in_original_four_differences {p : ℕ} [Fact p.Prime]
    (S : Finset (ZMod p)) (y : ZMod p → ℝ) (zero : ∀ x, x ∉ S → y x=0)
    (cap : ∀ x, 0 ≤ y x ∧ y x ≤ 1) {a : ℝ} (ap : 0 < a) (a1 : a ≤ 1)
    (mean : (𝔼 x, y x)=a) (t : ZMod p)
    (phase : ∀ χ ∈ originalHeavyChars y a, 0 ≤ (χ t).re) :
    ∃ w : FiberQuad (S : Set (ZMod p)), w.input=t := by
  classical
  let Λ := originalHeavyChars y a
  let W (χ : AddChar (ZMod p) ℂ) := (originalSpectrum y χ)^2
  obtain ⟨_,hz,tail⟩ := true_weighted_bohr_dictionary y cap ap a1 mean
  have w0 : W 0=a^4 := by dsimp only [W]; rw [original_spectrum_zero,mean]; ring
  have good : W 0 ≤ ∑ χ ∈ Λ, W χ*(χ t).re := by
    have one : W 0*((0:AddChar (ZMod p) ℂ) t).re ≤ ∑ χ ∈ Λ, W χ*(χ t).re :=
      single_le_sum (fun χ hχ => mul_nonneg (sq_nonneg _) (phase χ hχ)) hz
    simpa using one
  have rest : -(∑ χ ∈ Λᶜ, W χ) ≤ ∑ χ ∈ Λᶜ, W χ*(χ t).re := by
    rw [←sum_neg_distrib]
    apply sum_le_sum
    intro χ _
    have d := Complex.abs_re_le_norm (χ t)
    rw [χ.norm_apply] at d
    simpa using mul_le_mul_of_nonneg_left (abs_le.mp d).1 (sq_nonneg (originalSpectrum y χ))
  let f (z : ZMod p) := (y z:ℂ)
  have positive : 0 < (complexCorrelation (complexCorrelation f) t).re := by
    rw [show (complexCorrelation (complexCorrelation f) t).re=_ from original_correlation_fourier y t,
      ←sum_add_sum_compl Λ]
    change 0 < (∑ χ ∈ Λ, W χ*(χ t).re)+(∑ χ ∈ Λᶜ, W χ*(χ t).re)
    change (∑ χ ∈ Λᶜ, W χ) < a^4 at tail
    linarith
  by_contra miss
  have vanish := zero_weighted_fourfold_outside_original_support S f
    (fun x hx => by simp [f,zero x hx]) t miss
  rw [vanish] at positive
  exact (lt_irrefl _ positive)

end E138Regularity.PhysicalProbeSampling
