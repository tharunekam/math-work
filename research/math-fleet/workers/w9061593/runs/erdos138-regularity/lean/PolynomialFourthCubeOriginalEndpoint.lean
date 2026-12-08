import OriginalFourthCubeSeparateHeavySelector
import OriginalFourthCubeDensityCost

namespace E138Regularity.Higher
open Finset Complex Polynomial OMA.PhysicalPolarization
open E138Regularity.PhysicalProbeSampling
open scoped BigOperators

/-- A large ordinary cyclic U4 cube of a real bounded function yields
one original nonzero-stride physical box with a biaffine Fourier mode
and positive cubic-polynomial endpoint energy. Its minimum side costs
only a polynomial in that side, for fixed input cube energy. -/
theorem quantitative_polynomial_fourth_cube_original_endpoint (α : ℝ) (ap : 0<α) :
    ∃ γ : ℝ, 0<γ ∧ (α≤1 → (α/2)^938402940405061582≤γ) ∧ ∃ C E : ℕ, 0<C ∧ 0<E ∧
      ∀ (B p : ℕ) [Fact p.Prime], C*(B+1)^E≤p →
      ∀ f : ZMod p → ℝ, (∀ x, |f x|≤1) →
      (α≤𝔼 x : ZMod p, 𝔼 h : Fin 4 → ZMod p,
        ∏ w : Fin 4 → Bool, f (x+∑ j, if w j then h j else 0)) →
      ∃ (L : ℕ) (b : Fin 2 → ZMod p) (q : ZMod p) (c : Finset (Fin 2) → ZMod p),
        B≤L ∧ 0<L ∧ q≠0 ∧ 3*(2*L)≤p ∧ 8*(3*(2*L))*q.val≤p ∧
        (γ≤𝔼 j : Fin 2 → Fin L,
          let h := fun i => b i+q*((j i).val:ZMod p)
          Complex.normSq (𝔼 x : ZMod p, frequencyIntegrand f (physicalFrequency c h) ZMod.stdAddChar h x)) ∧
        ∃ P : Finset (Option (Fin 2)) → (ZMod p)[X], (∀ U, (P U).natDegree≤3) ∧
          γ≤(4:ℝ)^2*(𝔼 z : ZMod p, endpointBoxAverage
            (localizedTwist P f ZMod.stdAddChar q z b (fun j : Fin (2*L) => (j.val:ZMod p)))).re := by
  classical
  let d := min 1 (trimmedMass (α/2) (α/2) 2)
  have dp : 0<d := lt_min zero_lt_one (trimmed_mass_pos (by positivity) (by positivity) _)
  obtain ⟨η,ep,densityFloor,C,E,cp,ei,models⟩ := quantitative_polynomial_registered_planar_chart d dp
    (min_le_left _ _)
  let γ := ((α/2)*(η/192))/(8192/η^3)
  have gp : 0<γ := by dsimp only [γ]; positivity
  refine ⟨γ,gp,(fun au => fourth_cube_original_model_gain ap au ep densityFloor),C+4,E,by omega,ei,?_⟩
  intro B p inst large f hf energy
  letI : Fact p.Prime := inst
  have grows : 1≤(B+1)^E := Nat.succ_le_of_lt (pow_pos (by omega : 0<B+1) E)
  have room : C*(B+1)^E≤p :=
    (Nat.mul_le_mul_right _ (by omega : C≤C+4)).trans large
  have primeRoom : 3<p := by
    have base : C+4≤(C+4)*(B+1)^E := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (C+4) grows
    omega
  obtain ⟨S,g,den,horizontal,vertical,heavy⟩ := original_fourth_cube_separate_heavy_selector f hf α ap energy
  obtain ⟨cert,_,card⟩ := models B p room S g den horizontal vertical
  have cap : (cert.alternatives:ℝ)≤8192/η^3 := (le_div_iff₀ (pow_pos ep 3)).mpr card
  have capPos : 0<(cert.alternatives:ℝ) := by exact_mod_cast cert.alternativesPositive
  have gain : γ≤(α/2)*(η/192)/(cert.alternatives:ℝ) := div_le_div_of_nonneg_left
    (by positivity) capPos cap
  obtain ⟨L,b,q,c,sz,lp,nz,fit,drift,signal,P,degree,endpoints⟩ :=
    original_certificate_physical_box primeRoom f ZMod.stdAddChar (by positivity : 0≤α/2) heavy cert
  exact ⟨L,b,q,c,sz,lp,nz,fit,drift,gain.trans signal,P,degree,gain.trans endpoints⟩

/-- The uniform positive-gain formulation of the quantitative original U4 endpoint. -/
theorem polynomial_fourth_cube_original_endpoint (α : ℝ) (ap : 0<α) :
    ∃ γ : ℝ, 0<γ ∧ ∃ C E : ℕ, 0<C ∧ 0<E ∧
      ∀ (B p : ℕ) [Fact p.Prime], C*(B+1)^E≤p →
      ∀ f : ZMod p → ℝ, (∀ x, |f x|≤1) →
      (α≤𝔼 x : ZMod p, 𝔼 h : Fin 4 → ZMod p,
        ∏ w : Fin 4 → Bool, f (x+∑ j, if w j then h j else 0)) →
      ∃ (L : ℕ) (b : Fin 2 → ZMod p) (q : ZMod p) (c : Finset (Fin 2) → ZMod p),
        B≤L ∧ 0<L ∧ q≠0 ∧ 3*(2*L)≤p ∧ 8*(3*(2*L))*q.val≤p ∧
        (γ≤𝔼 j : Fin 2 → Fin L,
          let h := fun i => b i+q*((j i).val:ZMod p)
          Complex.normSq (𝔼 x : ZMod p, frequencyIntegrand f (physicalFrequency c h) ZMod.stdAddChar h x)) ∧
        ∃ P : Finset (Option (Fin 2)) → (ZMod p)[X], (∀ U, (P U).natDegree≤3) ∧
          γ≤(4:ℝ)^2*(𝔼 z : ZMod p, endpointBoxAverage
            (localizedTwist P f ZMod.stdAddChar q z b (fun j : Fin (2*L) => (j.val:ZMod p)))).re := by
  obtain ⟨γ,positive,_,rest⟩ := quantitative_polynomial_fourth_cube_original_endpoint α ap
  exact ⟨γ,positive,rest⟩

end E138Regularity.Higher
