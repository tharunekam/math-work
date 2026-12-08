import TwoTrueHeightsOnOriginalMixedBox
import OriginalFaceFreimanLaws

namespace E138Regularity.PhysicalProbeSampling
open Finset E138Regularity.OriginalMixedMark
open scoped BigOperators

/-- Each marked site in the genuine box admits the original four-corner
face decomposition at its two common field heights. The multipliers
use physical height differences in the original prime field. -/
theorem original_physical_two_slice_reconstruction {I : Type*} {p J : ℕ} [Fact p.Prime]
    {c : TruePhysicalChartPackage 1 p I p} {γ δ : ℝ}
    (Γ : FrozenOriginalDirectionRectangle J c γ δ) (A : Finset ((Fin 2 → ZMod p) × ZMod p))
    (F : (Fin 2 → ZMod p) → ZMod p → (I → ZMod p)) (B : OriginalAnchoredHeightPairBox Γ A F) :
    let height (k : Fin J) := B.box.baseHeight+k.val • Γ.step
    ∀ u ∈ B.marks, let x := c.origin+Γ.direction u.1
      let z := height u.2
      let s := height B.first
      let t := height B.second
      F x z = (∑ i, OMA.MixedDifferenceFaces.face F c.origin x z i)+
        ((t-z)/(t-s)) • OMA.MixedDifferenceFaces.mixed F c.origin x s+
        ((z-s)/(t-s)) • OMA.MixedDifferenceFaces.mixed F c.origin x t := by
  classical
  intro height u hu
  let h := Γ.direction u.1
  let row := univ.filter (fun j : Fin J => (u.1,j) ∈ B.box.marks)
  let M (y : ZMod p) := mixed (fun w => F w y) c.origin h
  have atMark (k : Fin J) (hk : k ∈ row) :
      M (B.box.baseHeight+k.val • Γ.step)=B.box.intercept u.1+k.val • c.vertical h Γ.step :=
    (B.box.actual (u.1,k) (mem_filter.mp hk).2).2.2.2.2
  obtain ⟨b,m,_,line⟩ := original_affine_height_coordinates J B.box.baseHeight Γ.step Γ.nonzero row M
    (B.box.intercept u.1) (c.vertical h Γ.step) atMark
  have fieldLine (k : Fin J) (hk : (u.1,k) ∈ B.box.marks) :
      OMA.MixedDifferenceFaces.mixed F c.origin (c.origin+h) (height k)=b+(height k) • m := by
    rw [←mixed_eq_original_faces]
    funext i
    exact line k (mem_filter.mpr ⟨mem_univ _,hk⟩) i
  obtain ⟨here,left,right⟩ := B.anchors u hu
  exact OMA.MixedDifferenceFaces.reconstruct_two_heights F c.origin (c.origin+h) (height u.2)
    (height B.first) (height B.second) B.fieldDistinct b m
    (fieldLine u.2 here) (fieldLine B.first left) (fieldLine B.second right)

/-- All three two-dimensional residual tasks inherit the original
Freiman order on physical domains described entirely by actual corners.
The fixed-height pair uses a single vector-valued horizontal map. -/
theorem physical_two_slice_original_freiman_laws {I : Type*} {p J : ℕ} [Fact p.Prime]
    {c : TruePhysicalChartPackage 1 p I p} {γ δ : ℝ}
    (Γ : FrozenOriginalDirectionRectangle J c γ δ) (A : Finset ((Fin 2 → ZMod p) × ZMod p))
    (F : (Fin 2 → ZMod p) → ZMod p → (I → ZMod p)) (B : OriginalAnchoredHeightPairBox Γ A F)
    (hor : ∀ z i w, IsAddFreimanHom 6 {t | (Function.update w i t,z) ∈ A} Set.univ
      (fun t => F (Function.update w i t) z))
    (ver : ∀ w, IsAddFreimanHom 6 {z | (w,z) ∈ A} Set.univ (F w)) :
    let live (x : Fin 2 → ZMod p) (z : ZMod p) := ∀ U : Finset (Fin 2), (OMA.MixedDifferenceFaces.vertex U c.origin x,z) ∈ A
    let height (k : Fin J) := B.box.baseHeight+k.val • Γ.step
    let s := height B.first
    let t := height B.second
    (∀ u ∈ B.marks, let x := c.origin+Γ.direction u.1
      live x (height u.2) ∧ live x s ∧ live x t) ∧
    (∀ i w, IsAddFreimanHom 6 {v | live (Function.update w i v) s ∧ live (Function.update w i v) t}
      Set.univ (fun v => (OMA.MixedDifferenceFaces.mixed F c.origin (Function.update w i v) s,
        OMA.MixedDifferenceFaces.mixed F c.origin (Function.update w i v) t))) ∧
    (∀ i j w z, IsAddFreimanHom 6 {v | live (Function.update w i v) z} Set.univ
      (fun v => OMA.MixedDifferenceFaces.face F c.origin (Function.update w i v) z j)) ∧
    (∀ j w, IsAddFreimanHom 6 {z | live w z} Set.univ (fun z => OMA.MixedDifferenceFaces.face F c.origin w z j)) := by
  classical
  intro live height s t
  refine ⟨?_,?_,?_,?_⟩
  · intro u hu
    obtain ⟨here,left,right⟩ := B.anchors u hu
    have yes (k : Fin J) (hk : (u.1,k) ∈ B.box.marks) :
        live (c.origin+Γ.direction u.1) (height k) :=
      fun U => (B.box.actual (u.1,k) hk).2.2.2.1 U
    exact ⟨yes u.2 here,yes B.first left,yes B.second right⟩
  · intro i w
    apply OMA.MixedDifferenceFaces.paired_original_height_law (A : Set _) F (fun i w z => hor z i w)
    exact fun v hv U => ⟨hv.1 U,hv.2 U⟩
  · intro i j w z
    exact (OMA.MixedDifferenceFaces.original_horizontal_face_laws (A : Set _) F
      (fun i w z => hor z i w) _ c.origin w i z (fun v hv => hv)).2 j
  · intro j w
    exact (OMA.MixedDifferenceFaces.original_vertical_face_laws (A : Set _) F ver _ c.origin w
      (fun z hz => hz)).2 j

end E138Regularity.PhysicalProbeSampling
