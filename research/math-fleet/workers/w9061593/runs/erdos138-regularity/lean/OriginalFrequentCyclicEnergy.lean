import ZeroExtendedPhysicalWindow

namespace E138Regularity.Higher
open Finset Complex Polynomial OMA.PhysicalPolarization
open scoped BigOperators ComplexConjugate

noncomputable def originalWindowSignal {p n:ℕ}
    (P:Finset (Option (Fin n))→(ZMod p)[X]) (f:ZMod p→ℝ) (χ:AddChar (ZMod p) ℂ)
    (q t:ZMod p) (b:Fin n→ZMod p) (v:Fin (n+1)→Bool) (j:ℕ) : ℂ :=
  let U:=physicalMask (finSuccEquiv' (0:Fin (n+1))) v
  let x:=t+(∑i∈U,Option.elim i 0 b)+q*(j:ZMod p)
  orientVertex v ((f x:ℂ)*χ ((P U).eval x))

private theorem original_window_unit {p n:ℕ} [Fact p.Prime]
    (P:Finset (Option (Fin n))→(ZMod p)[X]) (f:ZMod p→ℝ) (hf:∀ x,|f x|≤1)
    (χ:AddChar (ZMod p) ℂ) (q t:ZMod p) (b:Fin n→ZMod p)
    (v:Fin (n+1)→Bool) (j:ℕ) : ‖originalWindowSignal P f χ q t b v j‖≤1 := by
  unfold originalWindowSignal
  dsimp only
  rw [orientVertex_norm,norm_mul,Complex.norm_real,Real.norm_eq_abs,χ.norm_apply,mul_one]
  exact hf _

/-- Positive original localized Fourier mass produces a fixed polynomially
twisted original progression at positive density of true translates.
Each selected progression has large unrestricted Gowers energy after its
exact zero extension to the new group. -/
theorem original_frequent_ordinary_energy {p d L p':ℕ} [Fact p.Prime] [NeZero p']
    (large:d+2<p) (side:0<L) (fit:(d+2)*(2*L)≤p')
    (c:Finset (Fin (d+1))→ZMod p) (f:ZMod p→ℝ) (hf:∀ x,|f x|≤1)
    (χ:AddChar (ZMod p) ℂ) (b:Fin (d+1)→ZMod p) (q:ZMod p) {β:ℝ} (positive:0<β)
    (signal:β≤𝔼 j:Fin (d+1)→Fin L,
      let h (i:Fin (d+1)):=b i+q*((j i).val:ZMod p)
      Complex.normSq (𝔼 x:ZMod p,frequencyIntegrand f (physicalFrequency c h) χ h x)) :
    ∃ (P:Finset (Option (Fin (d+1)))→(ZMod p)[X]) (v:Fin (d+2)→Bool) (V:Finset (ZMod p)),
      (∀ U,(P U).natDegree≤d+2) ∧
      (β/(4:ℝ)^(d+1))*(p:ℝ)≤2*(2:ℝ)^(d+2)*(V.card:ℝ) ∧
      ∀ t∈V,
        ((((2*L:ℕ):ℝ)/(p':ℝ))^(2*(d+2))*((β/(4:ℝ)^(d+1))/2))^(2^(d+2):ℕ)≤
          ‖𝔼 x:ZMod p',𝔼 h:Fin (d+2)→ZMod p',
            physicalCubeProduct (fun _ : Fin (d+2)→Bool=>windowExtension ((d+2)*(2*L))
              (originalWindowSignal P f χ q t b v)) x h‖ := by
  obtain ⟨P,degV,V,degree,card,boxes⟩:=
    original_frequent_diagonal large side c f hf χ b q positive.le signal
  refine ⟨P,degV,V,degree,card,?_⟩
  intro t ht
  let g:=originalWindowSignal P f χ q t b degV
  have agree (z:Fin (d+2)→Fin (2*L)) :
      localizedTwist P f χ q t b (fun j:Fin (2*L)=>(j.val:ZMod p)) degV z=g (∑i,(z i).val) := by
    simp only [g,localizedTwist,originalWindowSignal,Nat.cast_sum]
  have box:=boxes t ht
  simp_rw [agree] at box
  exact true_window_ordinary_energy (n:=d) (by omega) fit g
    (original_window_unit P f hf χ q t b degV) (by positivity) box

end E138Regularity.Higher
