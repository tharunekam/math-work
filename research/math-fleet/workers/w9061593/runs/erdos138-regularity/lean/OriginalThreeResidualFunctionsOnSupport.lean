import ActualOriginalSpatialPlaneRequests
import OriginalPhysicalTwoSliceReconstruction

namespace E138Regularity.PhysicalProbeSampling
open Finset E138Regularity.OriginalMixedMark
open scoped BigOperators

def originalMixedTripleSupport {I : Type} {p J : ℕ} [Fact p.Prime]
    {c : TruePhysicalChartPackage 1 p I p} {γ δ : ℝ}
    {Γ : FrozenOriginalDirectionRectangle J c γ δ} {D : Finset ((Fin 2 → ZMod p) × ZMod p)}
    {F : (Fin 2 → ZMod p) → ZMod p → I → ZMod p} (B : OriginalAnchoredHeightPairBox Γ D F) :
    Set (Fin 3 → ZMod p) :=
  {v | ∃ u ∈ B.marks, v=![c.origin 0+Γ.direction u.1 0,c.origin 1+Γ.direction u.1 1,
    B.box.baseHeight+u.2.val • Γ.step]}

theorem original_mixed_support_spatial_box {I : Type} {p J : ℕ} [Fact p.Prime]
    {c : TruePhysicalChartPackage 1 p I p} {γ δ : ℝ}
    {Γ : FrozenOriginalDirectionRectangle J c γ δ} {D : Finset ((Fin 2 → ZMod p) × ZMod p)}
    {F : (Fin 2 → ZMod p) → ZMod p → I → ZMod p} (B : OriginalAnchoredHeightPairBox Γ D F) (jp : 0<J) :
    Nonempty (OriginalPhysicalSpatialBox p J (originalMixedTripleSupport B) ((δ*γ)^3/196608)) := by
  classical
  apply spatial_box_of_original_triples jp le_rfl Γ.xshape Γ.yshape ⟨le_rfl,by omega⟩
    (c.origin 0+Γ.base 0) (c.origin 1+Γ.base 1) B.box.baseHeight Γ.step Γ.nonzero Γ.drift B.marks B.mass
  intro u hu
  refine ⟨u,hu,?_⟩
  funext i
  fin_cases i <;> simp [FrozenOriginalDirectionRectangle.direction,nsmul_eq_mul,mul_comm,add_assoc]

/-- On the genuine spatial support, the three projections belong to
their actual corner domains and reconstruct the original marked value
exactly in terms of the two physical endpoint functions and both
original orientation faces. -/
theorem original_three_residual_functions_on_support {I : Type} {p J : ℕ} [Fact p.Prime]
    {c : TruePhysicalChartPackage 1 p I p} {γ δ : ℝ}
    {Γ : FrozenOriginalDirectionRectangle J c γ δ} {D : Finset ((Fin 2 → ZMod p) × ZMod p)}
    {F : (Fin 2 → ZMod p) → ZMod p → I → ZMod p} (B : OriginalAnchoredHeightPairBox Γ D F)
    (hor : ∀ z i w, IsAddFreimanHom 6 {t | (Function.update w i t,z) ∈ D} Set.univ
      (fun t => F (Function.update w i t) z))
    (ver : ∀ w, IsAddFreimanHom 6 {z | (w,z) ∈ D} Set.univ (F w)) :
    let s := B.box.baseHeight+B.first.val • Γ.step
    let t := B.box.baseHeight+B.second.val • Γ.step
    let R₀ := originalPairedSliceRequest (D : Set _) F c.origin s t hor
    let R₁ := originalYZFaceRequest (D : Set _) F c.origin hor ver
    let R₂ := originalZXFaceRequest (D : Set _) F c.origin hor ver
    ∀ v ∈ originalMixedTripleSupport B, let w := originalSpatialPlane v
      let yz := originalSpatialPlane (originalSpatialCycle v)
      let zx := originalSpatialPlane (originalSpatialUncycle v)
      (w,v 2) ∈ D ∧ w ∈ R₀.domain ∧ yz ∈ R₁.domain ∧ zx ∈ R₂.domain ∧
      ∀ i, F w (v 2) i=R₁.value yz i+R₂.value zx i+
        ((t-v 2)/(t-s))*R₀.value w (true,i)+((v 2-s)/(t-s))*R₀.value w (false,i) := by
  classical
  intro s t R₀ R₁ R₂ v hv w yz zx
  obtain ⟨u,hu,rep⟩ := hv
  let x := c.origin+Γ.direction u.1
  let z := B.box.baseHeight+u.2.val • Γ.step
  have wx : w=x := by rw [show w=originalSpatialPlane v by rfl,rep]; funext j; fin_cases j <;> rfl
  have vz : v 2=z := by rw [rep]; rfl
  have yi : yz=![x 1,z] := by rw [show yz=originalSpatialPlane (originalSpatialCycle v) by rfl,rep]; rfl
  have xi : zx=![z,x 0] := by rw [show zx=originalSpatialPlane (originalSpatialUncycle v) by rfl,rep]; rfl
  obtain ⟨whole,_,_,_⟩ := physical_two_slice_original_freiman_laws Γ D F B hor ver
  obtain ⟨here,left,right⟩ := whole u hu
  have live : originalLiveCorners (D : Set _) c.origin x z := here
  have top : OMA.MixedDifferenceFaces.vertex univ c.origin x=x := by funext i; simp [OMA.MixedDifferenceFaces.vertex]
  have anchor₀ : Function.update x 0 (c.origin 0)=![c.origin 0,x 1] := by funext j; fin_cases j <;> simp
  have anchor₁ : Function.update x 1 (c.origin 1)=![x 0,c.origin 1] := by funext j; fin_cases j <;> simp
  have onY := live_original_corners_at_axis_anchor (D : Set _) c.origin x z 0 live
  have onX := live_original_corners_at_axis_anchor (D : Set _) c.origin x z 1 live
  rw [anchor₀] at onY
  rw [anchor₁] at onX
  rw [wx,yi,xi,vz]
  refine ⟨by simpa only [top] using live univ,⟨left,right⟩,onY,onX,?_⟩
  intro i
  have atY := OMA.MixedDifferenceFaces.face_independent F c.origin x z 0 (c.origin 0)
  have atX := OMA.MixedDifferenceFaces.face_independent F c.origin x z 1 (c.origin 1)
  rw [anchor₀] at atY
  rw [anchor₁] at atX
  have rc := congrFun (original_physical_two_slice_reconstruction Γ D F B u hu) i
  change F x z i = ((∑ j : Fin 2, OMA.MixedDifferenceFaces.face F c.origin x z j)+
    ((t-z)/(t-s)) • OMA.MixedDifferenceFaces.mixed F c.origin x s+
    ((z-s)/(t-s)) • OMA.MixedDifferenceFaces.mixed F c.origin x t) i at rc
  simp only [Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply,smul_eq_mul,←atY,←atX] at rc
  exact rc

end E138Regularity.PhysicalProbeSampling
