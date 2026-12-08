import TrilinearStartsBiaffineSeed
import PowerSizedOriginalFourthCubeWindows

namespace E138Regularity.Higher
open Finset Complex Polynomial OMA.AP4Counting OMA.PhysicalPolarization
open scoped BigOperators

/-- Every member of the packed family of genuine quartically twisted
windows inherits any uniform consequence of ordinary fourth-cube mass.
This form keeps the disjoint original physical windows and the actual
chosen real or imaginary component. -/
theorem trilinear_packs_original_fourth_cube_consequences {p L p' : ℕ}
    [Fact p.Prime] [Fact p'.Prime] (large : 4<p) (side : 0<L)
    (oldFit : 4*(2*L)≤p) (newFit : 4*(2*L)≤p') (upper : p'≤4*(4*(2*L)))
    (c : Finset (Fin 3) → ZMod p) (f : ZMod p → ℝ) (hf : ∀ x, |f x|≤1)
    (b : Fin 3 → ZMod p) (q : ZMod p) (nz : q≠0) {β : ℝ} (bp : 0<β)
    (signal : β≤𝔼 j : Fin 3 → Fin L, let h (i : Fin 3) := b i+q*((j i).val:ZMod p)
      Complex.normSq (𝔼 x : ZMod p, frequencyIntegrand f (physicalFrequency c h) ZMod.stdAddChar h x))
    (Q : (ZMod p' → ℝ) → Prop)
    (consume : ∀ g : ZMod p' → ℝ, (∀ z, |g z|≤1) →
      (β^16/(2:ℝ)^640≤𝔼 x : ZMod p', 𝔼 h : Fin 4 → ZMod p',
        ∏ w : Fin 4 → Bool, g (x+∑ i, if w i then h i else 0)) → Q g) :
    let K := 4*(2*L)
    ∃ (P : Finset (Option (Fin 3)) → (ZMod p)[X]) (v : Fin 4 → Bool) (a : ZMod p)
      (J : Finset (Fin (p/K))),
      (∀ U, (P U).natDegree≤4) ∧
      (β/(4:ℝ)^3)*(p:ℝ)≤4*(2:ℝ)^4*(K:ℝ)*(J.card:ℝ) ∧
      Function.Injective (fun z : Fin (p/K) × Fin K => a+q*((z.1.val*K+z.2.val:ℕ):ZMod p)) ∧
      ∀ j ∈ J, ∃ π : ℂ → ℝ, (π=Complex.re ∨ π=Complex.im) ∧
        let t := a+q*((j.val*K:ℕ):ZMod p)
        let g : ZMod p' → ℝ := fun z => π (windowExtension K (originalWindowSignal P f ZMod.stdAddChar q t b v) z)
        Q g := by
  classical
  intro K
  obtain ⟨P,v,a,J,degree,mass,inj,windows⟩ := original_packed_real_energy (d:=2)
    large side oldFit newFit c f hf ZMod.stdAddChar b q nz bp signal
  refine ⟨P,v,a,J,degree,mass,inj,?_⟩
  intro j hj
  obtain ⟨π,component,energy⟩ := windows j hj
  let t := a+q*((j.val*K:ℕ):ZMod p)
  let g : ZMod p' → ℂ := windowExtension K (originalWindowSignal P f ZMod.stdAddChar q t b v)
  have bounded (z : ZMod p') : |π (g z)|≤1 := by
    have cap : ‖g z‖≤1 := genuine_window_bound (original_window_unit P f hf ZMod.stdAddChar q t b v) z
    rcases component with rfl|rfl
    · exact (Complex.abs_re_le_norm _).trans cap
    · exact (Complex.abs_im_le_norm _).trans cap
  have h := packed_real_energy_uniform (d:=2) (W:=2*L) (by omega) upper (Fact.out : p'.Prime).pos bp.le energy
  have realEnergy := original_quartic_energy_constant h
  rw [real_cube_norm_is_mass 1] at realEnergy
  exact ⟨π,component,consume (fun z => π (g z)) bounded realEnergy⟩

end E138Regularity.Higher
