import GenuineDisjointProgressionGrid
import OrdinaryCubeRealProjection

namespace E138Regularity.Higher
open Finset Complex Polynomial OMA.PhysicalPolarization
open scoped BigOperators ComplexConjugate

/-- Extract genuinely disjoint original progressions, each retaining large
ordinary real Gowers energy in the same new modulus. The polynomial,
vertex, common step, and disjoint grid are fixed before the real component
is selected on each retained progression. -/
theorem original_packed_real_energy {p d L p':ℕ} [Fact p.Prime] [NeZero p']
    (large:d+2<p) (side:0<L) (oldFit:(d+2)*(2*L)≤p) (newFit:(d+2)*(2*L)≤p')
    (c:Finset (Fin (d+1))→ZMod p) (f:ZMod p→ℝ) (hf:∀ x,|f x|≤1)
    (χ:AddChar (ZMod p) ℂ) (b:Fin (d+1)→ZMod p) (q:ZMod p) (nonzero:q≠0)
    {β:ℝ} (positive:0<β)
    (signal:β≤𝔼 j:Fin (d+1)→Fin L,
      let h (i:Fin (d+1)):=b i+q*((j i).val:ZMod p)
      Complex.normSq (𝔼 x:ZMod p,frequencyIntegrand f (physicalFrequency c h) χ h x)) :
    let K:=(d+2)*(2*L);
    ∃ (P:Finset (Option (Fin (d+1)))→(ZMod p)[X]) (v:Fin (d+2)→Bool) (a:ZMod p)
      (J:Finset (Fin (p/K))),
      (∀ U,(P U).natDegree≤d+2) ∧
      (β/(4:ℝ)^(d+1))*(p:ℝ)≤4*(2:ℝ)^(d+2)*(K:ℝ)*(J.card:ℝ) ∧
      Function.Injective (fun (z:Fin (p/K)×Fin K)=>a+q*((z.1.val*K+z.2.val:ℕ):ZMod p)) ∧
      ∀ j∈J,∃ π:ℂ→ℝ,(π=Complex.re ∨ π=Complex.im) ∧
        let t:=a+q*((j.val*K:ℕ):ZMod p);
        let g:ZMod p'→ℂ:=windowExtension K (originalWindowSignal P f χ q t b v);
        ((((2*L:ℕ):ℝ)/(p':ℝ))^(2*(d+2))*((β/(4:ℝ)^(d+1))/2))^(2^(d+2):ℕ) ≤
          (2:ℝ)^(2^(d+2):ℕ)*‖𝔼 x:ZMod p',𝔼 h:Fin (d+2)→ZMod p',
            physicalCubeProduct (fun (_:Fin (d+2)→Bool) z=>(π (g z):ℂ)) x h‖ := by
  dsimp only
  let K:=(d+2)*(2*L)
  obtain ⟨P,v,V,degree,card,energy⟩:=
    original_frequent_ordinary_energy large side newFit c f hf χ b q positive signal
  obtain ⟨a,J,cover,good,inj⟩:=genuine_disjoint_progression_grid
    (K:=K) (by dsimp [K];positivity) oldFit q nonzero V
  have mass:=mul_le_mul_of_nonneg_left cover (by positivity : 0≤2*(2:ℝ)^(d+2))
  refine ⟨P,v,a,J,degree,?_,inj,?_⟩
  · apply card.trans
    calc
      _ ≤ _ := mass
      _ = _ := by ring
  · intro j hj
    let t:=a+q*((j.val*K:ℕ):ZMod p)
    let g:ZMod p'→ℂ:=windowExtension K (originalWindowSignal P f χ q t b v)
    obtain ⟨π,which,projection⟩:=ordinary_energy_real_or_imag (m:=d+1) g
    exact ⟨π,which,(energy t (good j hj)).trans projection⟩

end E138Regularity.Higher
