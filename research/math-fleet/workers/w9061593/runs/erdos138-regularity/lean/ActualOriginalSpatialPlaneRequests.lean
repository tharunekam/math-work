import OriginalFaceFreimanLaws
import ThreePositiveOriginalSpatialPlanes

namespace E138Regularity.PhysicalProbeSampling
open OMA.MixedDifferenceFaces

def originalLiveCorners {G V : Type*} (A : Set ((Fin 2 → G) × V))
    (o x : Fin 2 → G) (z : V) : Prop :=
  ∀ U : Finset (Fin 2), (vertex U o x,z) ∈ A

theorem live_original_corners_at_axis_anchor {G V : Type*} (A : Set ((Fin 2 → G) × V))
    (o x : Fin 2 → G) (z : V) (i : Fin 2) (all : originalLiveCorners A o x z) :
    originalLiveCorners A o (Function.update x i (o i)) z := by
  classical
  intro U
  have same : vertex U o (Function.update x i (o i))=vertex (U.erase i) o x := by
    funext j
    by_cases h : j=i
    · subst j
      simp [vertex]
    · simp [vertex,Function.update_of_ne h,h]
  rw [same]
  exact all (U.erase i)

def originalPairProjection {p : ℕ} (I : Type) :
    ((I → ZMod p) × (I → ZMod p)) →+ ((Bool × I) → ZMod p) where
  toFun v j := if j.1 then v.1 j.2 else v.2 j.2
  map_zero' := by funext j; cases j with | mk b i => cases b <;> rfl
  map_add' := by intro x y; funext j; cases j with | mk b i => cases b <;> rfl

noncomputable def originalPairedSliceRequest {I : Type} {p : ℕ}
    (A : Set ((Fin 2 → ZMod p) × ZMod p)) (F : (Fin 2 → ZMod p) → ZMod p → I → ZMod p)
    (o : Fin 2 → ZMod p) (s t : ZMod p)
    (hor : ∀ z i w, IsAddFreimanHom 6 {u | (Function.update w i u,z) ∈ A} Set.univ
      (fun u => F (Function.update w i u) z)) : OriginalSpatialPlaneRequest p (Bool × I) where
  domain := {x | originalLiveCorners A o x s ∧ originalLiveCorners A o x t}
  value := fun x => originalPairProjection I (mixed F o x s,mixed F o x t)
  law := by
    intro i w
    let T : Set (ZMod p) := {u | originalLiveCorners A o (Function.update w i u) s ∧
      originalLiveCorners A o (Function.update w i u) t}
    have first := paired_original_height_law A F (fun i w z => hor z i w) T o w i s t
      (fun v hv U => ⟨hv.1 U,hv.2 U⟩)
    have hom : IsAddFreimanHom 6 Set.univ Set.univ (originalPairProjection (p:=p) I) :=
      AddHomClass.isAddFreimanHom _ (fun _ _ => Set.mem_univ _)
    exact hom.comp first

def originalBivariatePlaneRequest {p : ℕ} {I : Type} (D : ZMod p → ZMod p → Prop)
    (f : ZMod p → ZMod p → I → ZMod p)
    (horizontal : ∀ y, IsAddFreimanHom 6 {x | D x y} Set.univ (fun x => f x y))
    (vertical : ∀ x, IsAddFreimanHom 6 {y | D x y} Set.univ (f x)) : OriginalSpatialPlaneRequest p I where
  domain := {w | D (w 0) (w 1)}
  value := fun w => f (w 0) (w 1)
  law := by
    intro i w
    fin_cases i
    · have upd (u : ZMod p) : Function.update w 0 u=![u,w 1] := by funext j; fin_cases j <;> simp
      simpa only [upd] using horizontal (w 1)
    · have upd (u : ZMod p) : Function.update w 1 u=![w 0,u] := by funext j; fin_cases j <;> simp
      simpa only [upd] using vertical (w 0)

noncomputable def originalYZFaceRequest {I : Type} {p : ℕ}
    (A : Set ((Fin 2 → ZMod p) × ZMod p)) (F : (Fin 2 → ZMod p) → ZMod p → I → ZMod p)
    (o : Fin 2 → ZMod p)
    (hor : ∀ z i w, IsAddFreimanHom 6 {u | (Function.update w i u,z) ∈ A} Set.univ
      (fun u => F (Function.update w i u) z))
    (ver : ∀ w, IsAddFreimanHom 6 {z | (w,z) ∈ A} Set.univ (F w)) : OriginalSpatialPlaneRequest p I :=
  originalBivariatePlaneRequest (fun y z => originalLiveCorners A o ![o 0,y] z)
    (fun y z => face F o ![o 0,y] z 0) (by
      intro z
      have upd (y : ZMod p) : Function.update (![o 0,0] : Fin 2 → ZMod p) 1 y=![o 0,y] := by
        funext j; fin_cases j <;> simp
      have L := (original_horizontal_face_laws A F (fun i w z => hor z i w)
        {y | originalLiveCorners A o ![o 0,y] z} o ![o 0,0] 1 z
        (fun y hy => by rw [upd]; exact hy)).2 0
      simpa only [upd] using L) (fun y => (original_vertical_face_laws A F ver
        {z | originalLiveCorners A o ![o 0,y] z} o ![o 0,y] (fun z hz => hz)).2 0)

noncomputable def originalZXFaceRequest {I : Type} {p : ℕ}
    (A : Set ((Fin 2 → ZMod p) × ZMod p)) (F : (Fin 2 → ZMod p) → ZMod p → I → ZMod p)
    (o : Fin 2 → ZMod p)
    (hor : ∀ z i w, IsAddFreimanHom 6 {u | (Function.update w i u,z) ∈ A} Set.univ
      (fun u => F (Function.update w i u) z))
    (ver : ∀ w, IsAddFreimanHom 6 {z | (w,z) ∈ A} Set.univ (F w)) : OriginalSpatialPlaneRequest p I :=
  originalBivariatePlaneRequest (fun z x => originalLiveCorners A o ![x,o 1] z)
    (fun z x => face F o ![x,o 1] z 1) (fun x => (original_vertical_face_laws A F ver
      {z | originalLiveCorners A o ![x,o 1] z} o ![x,o 1] (fun z hz => hz)).2 1) (by
      intro z
      have upd (x : ZMod p) : Function.update (![0,o 1] : Fin 2 → ZMod p) 0 x=![x,o 1] := by
        funext j; fin_cases j <;> simp
      have L := (original_horizontal_face_laws A F (fun i w z => hor z i w)
        {x | originalLiveCorners A o ![x,o 1] z} o ![0,o 1] 0 z
        (fun x hx => by rw [upd]; exact hx)).2 1
      simpa only [upd] using L)

end E138Regularity.PhysicalProbeSampling
