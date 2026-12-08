import OriginalThreeResidualFunctionsOnSupport
import AssembleOriginalSpatialTrilinear

namespace E138Regularity.PhysicalProbeSampling
open Finset E138Regularity.OriginalMixedMark

/-- Assemble the positive original spatial support after the three
residual models were selected. The resulting trilinear predictor agrees
with the actual original function, at its genuine marked physical sites. -/
theorem trilinear_on_true_spatial_box {I : Type} {p J B₀ : ℕ} [Fact p.Prime]
    {c : TruePhysicalChartPackage 1 p I p} {γ δ ε : ℝ}
    {Γ : FrozenOriginalDirectionRectangle J c γ δ} {D : Finset ((Fin 2 → ZMod p) × ZMod p)}
    {F : (Fin 2 → ZMod p) → ZMod p → I → ZMod p} (B : OriginalAnchoredHeightPairBox Γ D F)
    (hor : ∀ z i w, IsAddFreimanHom 6 {t | (Function.update w i t,z) ∈ D} Set.univ
      (fun t => F (Function.update w i t) z))
    (ver : ∀ w, IsAddFreimanHom 6 {z | (w,z) ∈ D} Set.univ (F w))
    (m₀ : Fin 4 → Bool × I → ZMod p) (m₁ m₂ : Fin 4 → I → ZMod p) :
    let s := B.box.baseHeight+B.first.val • Γ.step
    let t := B.box.baseHeight+B.second.val • Γ.step
    let R₀ := originalPairedSliceRequest (D : Set _) F c.origin s t hor
    let R₁ := originalYZFaceRequest (D : Set _) F c.origin hor ver
    let R₂ := originalZXFaceRequest (D : Set _) F c.origin hor ver
    OriginalPhysicalSpatialBox p B₀
      {v | v ∈ originalMixedTripleSupport B ∧ R₀.models m₀ v ∧ R₁.models m₁ (originalSpatialCycle v) ∧
        R₂.models m₂ (originalSpatialUncycle v)} ε →
    ∃ m : Fin 8 → I → ZMod p, Nonempty (OriginalPhysicalSpatialBox p B₀
      {v | (originalSpatialPlane v,v 2) ∈ D ∧ ∀ i, F (originalSpatialPlane v) (v 2) i=
        originalSpatialTrilinear (fun j => m j i) v} ε) := by
  classical
  intro s t R₀ R₁ R₂ box
  obtain ⟨m,identity⟩ := assemble_original_spatial_trilinear s t m₀ m₁ m₂
  refine ⟨m,⟨box.enlargeDomain ?_⟩⟩
  intro v hv
  obtain ⟨hit,xy,yz,zx⟩ := hv
  obtain ⟨site,_,_,_,formula⟩ := original_three_residual_functions_on_support B hor ver v hit
  refine ⟨site,?_⟩
  intro i
  have hs : R₀.value (originalSpatialPlane v) (true,i)=
      originalBiaffineValue (fun j => m₀ j (true,i)) (v 0) (v 1) := xy (true,i)
  have ht : R₀.value (originalSpatialPlane v) (false,i)=
      originalBiaffineValue (fun j => m₀ j (false,i)) (v 0) (v 1) := xy (false,i)
  have hy : R₁.value (originalSpatialPlane (originalSpatialCycle v)) i=
      originalBiaffineValue (fun j => m₁ j i) (v 1) (v 2) := yz i
  have hx : R₂.value (originalSpatialPlane (originalSpatialUncycle v)) i=
      originalBiaffineValue (fun j => m₂ j i) (v 2) (v 0) := zx i
  have eq := formula i
  change F (originalSpatialPlane v) (v 2) i=R₁.value (originalSpatialPlane (originalSpatialCycle v)) i+
    R₂.value (originalSpatialPlane (originalSpatialUncycle v)) i+
    ((t-v 2)/(t-s))*R₀.value (originalSpatialPlane v) (true,i)+
    ((v 2-s)/(t-s))*R₀.value (originalSpatialPlane v) (false,i) at eq
  rw [hy,hx,hs,ht] at eq
  exact eq.trans (identity v i)

end E138Regularity.PhysicalProbeSampling
