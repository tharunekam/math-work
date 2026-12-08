import GenuineFifthCubePositivePhysicalTrilinearModel
import PhysicalTrilinearBoxToRegisteredSignal
import SignalToPhysicalEndpointBox

namespace E138Regularity.Higher
open Finset Complex Polynomial OMA.PhysicalPolarization E138Regularity.PhysicalProbeSampling
open scoped BigOperators

/-- Starting from the ordinary U5 cube of a bounded real function,
one registered physical trilinear Fourier model has positive average
and therefore yields genuine quartic-polynomial endpoint energy. At a
fixed signal level the prime need only grow polynomially in the side. -/
theorem polynomial_fifth_cube_original_quartic_endpoint_with_drift (α : ℝ) (ap : 0<α) :
    ∃ β : ℝ, 0<β ∧ β≤1 ∧ ∃ C E : ℕ, 0<C ∧ 0<E ∧
      ∀ (B p : ℕ) [Fact p.Prime], C*(B+1)^E≤p →
      ∀ f : ZMod p → ℝ, (∀ x, |f x|≤1) →
      (α≤𝔼 x : ZMod p, 𝔼 h : Fin 5 → ZMod p,
        ∏ w : Fin 5 → Bool, f (x+∑ j, if w j then h j else 0)) →
      ∃ (L : ℕ) (b : Fin 3 → ZMod p) (q : ZMod p) (c : Finset (Fin 3) → ZMod p),
        B≤L ∧ 0<L ∧ q≠0 ∧ 4*(2*L)≤p ∧ 24*(q.val*L)≤p ∧
        (β≤𝔼 j : Fin 3 → Fin L,
          let h := fun i => b i+q*((j i).val:ZMod p)
          Complex.normSq (𝔼 x : ZMod p, frequencyIntegrand f (physicalFrequency c h) ZMod.stdAddChar h x)) ∧
        ∃ P : Finset (Option (Fin 3)) → (ZMod p)[X], (∀ U, (P U).natDegree≤4) ∧
          β≤(4:ℝ)^3*(𝔼 z : ZMod p, endpointBoxAverage
            (localizedTwist P f ZMod.stdAddChar q z b (fun j : Fin (2*L) => (j.val:ZMod p)))).re := by
  classical
  obtain ⟨d,dp,_,C,E,cp,ep,model⟩ := genuine_fifth_cube_positive_physical_trilinear_model α ap
  let β := min 1 ((α/2)*d/8)
  have bp : 0<β := lt_min (by norm_num) (by positivity)
  refine ⟨β,bp,min_le_left _ _,C,E,cp,ep,?_⟩
  intro B p inst room f hf input
  letI : Fact p.Prime := inst
  obtain ⟨m,⟨box⟩⟩ := model B p room f hf input
  obtain ⟨c,identity⟩ := original_trilinear_frequency_mask m
  let W (h : Fin 3 → ZMod p) := Complex.normSq (𝔼 x : ZMod p,
    frequencyIntegrand f (physicalFrequency c h) ZMod.stdAddChar h x)
  have place (v : Fin 3 → ZMod p) : Fin.cons (v 2) (originalSpatialPlane v)=originalSpatialUncycle v := by
    funext i; fin_cases i <;> rfl
  have correct (v) (hv : α/2≤Complex.normSq (𝔼 x : ZMod p,
      frequencyIntegrand f (originalSpatialTrilinear m v) ZMod.stdAddChar (Fin.cons (v 2) (originalSpatialPlane v)) x)) :
      α/2≤W (originalSpatialUncycle v) := by
    dsimp only [W]
    rw [identity,original_spatial_cycle_uncycle]
    simpa only [place] using hv
  let orig := box.enlargeDomain (T:={v | α/2≤W (originalSpatialUncycle v)}) correct
  obtain ⟨wide,side,fit,score⟩ := original_spatial_box_cube_average dp.le (by positivity : 0≤α/2) W
    (fun _ => Complex.normSq_nonneg _) orig
  have signal := (min_le_right 1 ((α/2)*d/8)).trans score
  let L := 2*orig.K
  let b := originalSpatialUncycle orig.base
  refine ⟨L,b,orig.step,c,wide,side,orig.nonzero,fit,?_,signal,?_⟩
  · calc
      24*(orig.step.val*L)=48*(orig.step.val*orig.K) := by dsimp only [L]; ring
      _ ≤ p := orig.drift
  · exact signal_to_physical_box (by omega : 3+1<p) side c f ZMod.stdAddChar b orig.step signal

theorem polynomial_fifth_cube_original_quartic_endpoint (α : ℝ) (ap : 0<α) :
    ∃ β : ℝ, 0<β ∧ β≤1 ∧ ∃ C E : ℕ, 0<C ∧ 0<E ∧
      ∀ (B p : ℕ) [Fact p.Prime], C*(B+1)^E≤p →
      ∀ f : ZMod p → ℝ, (∀ x, |f x|≤1) →
      (α≤𝔼 x : ZMod p, 𝔼 h : Fin 5 → ZMod p,
        ∏ w : Fin 5 → Bool, f (x+∑ j, if w j then h j else 0)) →
      ∃ (L : ℕ) (b : Fin 3 → ZMod p) (q : ZMod p) (c : Finset (Fin 3) → ZMod p),
        B≤L ∧ 0<L ∧ q≠0 ∧ 4*(2*L)≤p ∧
        (β≤𝔼 j : Fin 3 → Fin L,
          let h := fun i => b i+q*((j i).val:ZMod p)
          Complex.normSq (𝔼 x : ZMod p, frequencyIntegrand f (physicalFrequency c h) ZMod.stdAddChar h x)) ∧
        ∃ P : Finset (Option (Fin 3)) → (ZMod p)[X], (∀ U, (P U).natDegree≤4) ∧
          β≤(4:ℝ)^3*(𝔼 z : ZMod p, endpointBoxAverage
            (localizedTwist P f ZMod.stdAddChar q z b (fun j : Fin (2*L) => (j.val:ZMod p)))).re := by
  obtain ⟨β,bp,bu,C,E,cp,ep,all⟩ := polynomial_fifth_cube_original_quartic_endpoint_with_drift α ap
  refine ⟨β,bp,bu,C,E,cp,ep,?_⟩
  intro B p inst room f hf high
  letI : Fact p.Prime := inst
  obtain ⟨L,b,q,c,span,lp,nz,fit,_,score,ends⟩ := all B p room f hf high
  exact ⟨L,b,q,c,span,lp,nz,fit,score,ends⟩

end E138Regularity.Higher
