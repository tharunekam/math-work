import RestoreComponent

namespace Ramsey552.CloudContraction
open Ramsey552.RestoreComponent

private theorem append {V : Type} {E : V → V → Prop} {a b c : V} (w : Walk E a b)
    (v : Walk E b c) : Walk E a c := by
  induction v with
  | refl => exact w
  | tail _ e ih => exact .tail ih e

/-- A concrete partition into reachable fibres. Each edge projects to an
equality or a base edge, and each base edge has an actual lift. Labels
outside the image may be isolated. -/
structure Contraction {V W : Type} (H : V → V → Prop) (G : W → W → Prop) where
  project : V → W
  connectedFibre : ∀ x y, project x = project y → Walk H x y
  projectEdge : ∀ x y, H x y → project x = project y ∨ G (project x) (project y)
  liftEdge : ∀ u v, G u v → ∃ x y, project x = u ∧ project y = v ∧ H x y

/-- Contraction of connected vertex clouds preserves the entire path
component relation on the surviving original vertices. -/
theorem reachability {V W : Type} {H : V → V → Prop} {G : W → W → Prop}
    (C : Contraction H G) (x y : V) : Walk H x y ↔ Walk G (C.project x) (C.project y) := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | tail h e ih =>
      rcases C.projectEdge _ _ e with eq | next
      · rw [← eq]; exact ih
      · exact .tail ih next
  · have lift {u v : W} (h : Walk G u v) :
        ∀ a b, C.project a = u → C.project b = v → Walk H a b := by
      induction h with
      | refl =>
        intro a b ha hb
        exact C.connectedFibre _ _ (ha.trans hb.symm)
      | tail _ e ih =>
        intro a b ha hb
        obtain ⟨p,q,hp,hq,pq⟩ := C.liftEdge _ _ e
        exact append (.tail (ih a p ha hp) pq) (C.connectedFibre q b (hq.trans hb.symm))
    intro h
    exact lift h x y rfl rfl

#print axioms reachability

/-- Surviving tokens at an undeleted base vertex. A leaf represents a
T-side port whose counterpart belongs to this base vertex. -/
inductive Token (P Q L : Type) where
  | port (p : P)
  | dummy (q : Q)
  | leaf (r : L)

abbrev Vertex {I : Type} (P Q L : I → Type) := (i : I) × Token (P i) (Q i) (L i)

/-- Complete local bipartite clouds, pendant T-side ports, and crossings
between U-side ports. This is the U-containing part of a normalized
half-edge gadget deletion. -/
inductive CoreEdge {I : Type} {P Q L : I → Type} (attach : ∀ i, L i → P i)
    (cross : ∀ i j, P i → P j → Prop) : Vertex P Q L → Vertex P Q L → Prop where
  | pd (i p q) : CoreEdge attach cross ⟨i,.port p⟩ ⟨i,.dummy q⟩
  | dp (i q p) : CoreEdge attach cross ⟨i,.dummy q⟩ ⟨i,.port p⟩
  | lp (i r) : CoreEdge attach cross ⟨i,.leaf r⟩ ⟨i,.port (attach i r)⟩
  | pl (i r) : CoreEdge attach cross ⟨i,.port (attach i r)⟩ ⟨i,.leaf r⟩
  | pp (i j p q) : cross i j p q → CoreEdge attach cross ⟨i,.port p⟩ ⟨j,.port q⟩

/-- Each surviving U cloud has a port and a dummy. Prove its actual
gadget component using the original crossings and the extra leaves. -/
theorem normalizedCoreReachability {I : Type} {P Q L : I → Type}
    (port : ∀ i, P i) (dummy : ∀ i, Q i) (attach : ∀ i, L i → P i)
    (cross : ∀ i j, P i → P j → Prop) (x y : Vertex P Q L) :
    Walk (CoreEdge (Q:=Q) attach cross) x y ↔
      Walk (fun i j => ∃ p q, cross i j p q) x.1 y.1 := by
  let H := CoreEdge (Q:=Q) attach cross
  have toPivot (i : I) (v : Token (P i) (Q i) (L i)) :
      Walk H ⟨i,v⟩ ⟨i,.dummy (dummy i)⟩ := by
    cases v with
    | port p => exact .tail (.refl _) (.pd _ _ _)
    | dummy q => exact .tail (.tail (.refl _) (.dp _ _ (port i))) (.pd _ _ _)
    | leaf r => exact .tail (.tail (.refl _) (.lp _ _)) (.pd _ _ _)
  have fromPivot (i : I) (v : Token (P i) (Q i) (L i)) :
      Walk H ⟨i,.dummy (dummy i)⟩ ⟨i,v⟩ := by
    cases v with
    | port p => exact .tail (.refl _) (.dp _ _ _)
    | dummy q => exact .tail (.tail (.refl _) (.dp _ _ (port i))) (.pd _ _ _)
    | leaf r => exact .tail (.tail (.refl _) (.dp _ _ _)) (.pl _ _)
  let C : Contraction H (fun i j => ∃ p q, cross i j p q) := {
    project := Sigma.fst
    connectedFibre := by
      intro ⟨i,v⟩ ⟨j,w⟩ eq
      change i=j at eq
      subst j
      exact append (toPivot i v) (fromPivot i w)
    projectEdge := by
      intro _ _ he
      cases he with
      | pd => exact Or.inl rfl
      | dp => exact Or.inl rfl
      | lp => exact Or.inl rfl
      | pl => exact Or.inl rfl
      | pp i j p q h => exact Or.inr ⟨p,q,h⟩
    liftEdge := by
      intro i j ⟨p,q,h⟩
      exact ⟨⟨i,.port p⟩,⟨j,.port q⟩,rfl,rfl,.pp i j p q h⟩
  }
  exact reachability C x y

#print axioms normalizedCoreReachability

end Ramsey552.CloudContraction
