import OriginalWindowRestartsFrequency
import OriginalPackedEnergyConstants

namespace E138Regularity.Higher
open Finset Complex Polynomial OMA.AP4Counting OMA.PhysicalPolarization
open scoped BigOperators

/-- On each member of a single grid of genuinely disjoint original
quartic windows, the trilinear Fourier signal produces the actual
two-direction Fourier graph for the next biaffine model. -/
theorem trilinear_starts_biaffine_seed {p L p':ℕ} [Fact p.Prime] [Fact p'.Prime]
    (large:4<p) (side:0<L) (oldFit:4*(2*L)≤p) (newFit:4*(2*L)≤p')
    (upper:p'≤4*(4*(2*L))) (c:Finset (Fin 3)→ZMod p) (f:ZMod p→ℝ) (hf:∀ x,|f x|≤1)
    (χ:AddChar (ZMod p) ℂ) (b:Fin 3→ZMod p) (q:ZMod p) (nonzero:q≠0) {β:ℝ}
    (pos:0<β) (signal:β≤𝔼 j:Fin 3→Fin L,
      let h (i:Fin 3):=b i+q*((j i).val:ZMod p)
      Complex.normSq (𝔼 x:ZMod p,frequencyIntegrand f (physicalFrequency c h) χ h x)) :
    let K:=4*(2*L);let α:=β^16/(2:ℝ)^640;
    ∃ (P:Finset (Option (Fin 3))→(ZMod p)[X]) (v:Fin 4→Bool) (a:ZMod p)
      (J:Finset (Fin (p/K))),
      (∀ U,(P U).natDegree≤4) ∧
      (β/(4:ℝ)^3)*(p:ℝ)≤4*(2:ℝ)^4*(K:ℝ)*(J.card:ℝ) ∧
      Function.Injective (fun (z:Fin (p/K)×Fin K)=>a+q*((z.1.val*K+z.2.val:ℕ):ZMod p)) ∧
      ∀ j∈J,∃ π:ℂ→ℝ,(π=Complex.re ∨ π=Complex.im) ∧
        let t:=a+q*((j.val*K:ℕ):ZMod p);
        let g:ZMod p'→ℝ:=fun z=>π (windowExtension K (originalWindowSignal P f χ q t b v) z);
        ∃ (ξ:(Fin 2→ZMod p')→AddChar (ZMod p') ℂ) (A:Finset (Fin 2→ZMod p')),
          α/2*(Fintype.card (Fin 2→ZMod p'):ℝ)≤A.card ∧
          ∀ h∈A,α/2≤Complex.normSq (fourierCoeff (fun x=>(multiDerivative g h x:ℂ)) (ξ h)) := by
  dsimp only
  obtain ⟨P,v,a,J,deg,cover,inj,windows⟩:=original_packed_real_energy (d:=2)
    large side oldFit newFit c f hf χ b q nonzero pos signal
  refine ⟨P,v,a,J,deg,cover,inj,?_⟩
  intro j hj
  obtain ⟨π,realComponent,energy⟩:=windows j hj
  refine ⟨π,realComponent,?_⟩
  let K:=4*(2*L)
  let t:=a+q*((j.val*K:ℕ):ZMod p)
  let g:ZMod p'→ℂ:=windowExtension K (originalWindowSignal P f χ q t b v)
  have bounded (z:ZMod p') : |π (g z)|≤1:=by
    have cap:‖g z‖≤1:=genuine_window_bound (original_window_unit P f hf χ q t b v) z
    rcases realComponent with rfl|rfl
    · exact (Complex.abs_re_le_norm _).trans cap
    · exact (Complex.abs_im_le_norm _).trans cap
  have ho:=packed_real_energy_uniform (d:=2) (W:=2*L) (by omega) upper
    (Fact.out:p'.Prime).pos pos.le energy
  exact ordinary_window_restarts_frequency 1 (fun z=>π (g z)) bounded (by positivity)
    (original_quartic_energy_constant ho)

end E138Regularity.Higher
