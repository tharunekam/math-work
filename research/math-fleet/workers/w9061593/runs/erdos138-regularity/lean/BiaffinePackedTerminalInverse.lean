import OriginalPackedEnergyConstants
import OrdinaryEnergyToTerminalCubic

namespace E138Regularity.Higher
open Finset Complex Polynomial OMA.AP4Counting OMA.PhysicalPolarization
open scoped BigOperators

/-- At the final biaffine localization the eighth-root normalization pays
only 28 bits on the amplitude passed to the stock cubic inverse. -/
theorem biaffine_terminal_amplitude {β E:ℝ} (pos:0≤β) (h:β^8/(2:ℝ)^221≤E) :
    (β/(2:ℝ)^28)^8≤E := by
  apply le_trans _ h
  rw [div_pow,←pow_mul]
  apply div_le_div_of_nonneg_left (pow_nonneg pos _) (by positivity)
  norm_num

private theorem projection_bounded (π:ℂ→ℝ) (which:π=Complex.re ∨ π=Complex.im)
    (z:ℂ) (bound:‖z‖≤1) : |π z|≤1 := by
  rcases which with rfl|rfl
  · exact (Complex.abs_re_le_norm _).trans bound
  · exact (Complex.abs_im_le_norm _).trans bound

/-- The actual original biaffine Fourier signal produces a disjoint
family in the old prime. On every retained member the genuine zero-
extended real component satisfies a common polynomial-mass terminal
quadratic approximation, with its own honest nonzero direction. -/
theorem biaffine_packed_terminal_inverse {p L p':ℕ} [Fact p.Prime] [Fact p'.Prime]
    (large:3<p) (side:0<L) (oldFit:3*(2*L)≤p) (newFit:3*(2*L)≤p') (upper:p'≤4*(3*(2*L)))
    (c:Finset (Fin 2)→ZMod p) (f:ZMod p→ℝ) (hf:∀ x,|f x|≤1)
    (χ:AddChar (ZMod p) ℂ) (b:Fin 2→ZMod p) (q:ZMod p) (nonzero:q≠0)
    {β:ℝ} (positive:0<β) (unit:β≤1)
    (size:(2:ℝ)^220*Real.log (3/(β/(2:ℝ)^28))^12≤Real.log (p':ℝ))
    (signal:β≤𝔼 j:Fin 2→Fin L,
      let h (i:Fin 2):=b i+q*((j i).val:ZMod p)
      Complex.normSq (𝔼 x:ZMod p,frequencyIntegrand f (physicalFrequency c h) χ h x)) :
    let K:=3*(2*L);
    let δ:=β/(2:ℝ)^28;
    ∃ (P:Finset (Option (Fin 2))→(ZMod p)[X]) (v:Fin 3→Bool) (a:ZMod p)
      (J:Finset (Fin (p/K))),
      (∀ U,(P U).natDegree≤3) ∧
      (β/(4:ℝ)^2)*(p:ℝ)≤4*(2:ℝ)^3*(K:ℝ)*(J.card:ℝ) ∧
      Function.Injective (fun (z:Fin (p/K)×Fin K)=>a+q*((z.1.val*K+z.2.val:ℕ):ZMod p)) ∧
      ∀ j∈J,∃ π:ℂ→ℝ,(π=Complex.re ∨ π=Complex.im) ∧
        let t:=a+q*((j.val*K:ℕ):ZMod p);
        let g:ZMod p'→ℂ:=windowExtension K (originalWindowSignal P f χ q t b v);
        ∃ (N:ℕ) (r:ZMod p') (θ φ:ZMod p'→ℝ),r≠0 ∧
          Real.exp (Real.log (p':ℝ)/((2:ℝ)^104*Real.log (3/δ)^5))≤(N:ℝ) ∧ N≤p' ∧
          (p':ℝ)*(N:ℝ)*((δ^8/2)*(δ/2)^10000/2)≤
            ∑ z:ZMod p',‖∑ i∈range N,((π (g (z+i•r))):ℂ)*quadraticPhase (θ z) (φ z) i‖ := by
  dsimp only
  obtain ⟨P,v,a,J,degrees,covered,disjoint,local⟩:=original_packed_real_energy (d:=1)
    large side oldFit newFit c f hf χ b q nonzero positive signal
  refine ⟨P,v,a,J,degrees,covered,disjoint,?_⟩
  intro j hj
  obtain ⟨π,which,h⟩:=local j hj
  refine ⟨π,which,?_⟩
  let K:=3*(2*L)
  let t:=a+q*((j.val*K:ℕ):ZMod p)
  let g:ZMod p'→ℂ:=windowExtension K (originalWindowSignal P f χ q t b v)
  have bound (z:ZMod p') : |π (g z)|≤1:=
    projection_bounded π which _ (genuine_window_bound (original_window_unit P f hf χ q t b v) z)
  have ho:=packed_real_energy_uniform (d:=1) (W:=2*L) (by omega) upper
    (Fact.out:p'.Prime).pos positive.le h
  have gain:=biaffine_terminal_amplitude positive.le (original_cubic_energy_constant positive.le ho)
  have small:β/(2:ℝ)^28≤1:=by apply (div_le_one (by positivity)).mpr;linarith only [unit,show (1:ℝ)≤2^28 by norm_num]
  exact quadratic_windows_of_ordinary_energy (fun z=>π (g z)) bound (β/(2:ℝ)^28)
    (by positivity) small size gain

end E138Regularity.Higher
