import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace OrdinalRay

open SimpleGraph Set

/-- A coloring of the induced subgraph, written on the ambient vertex
type so that disjoint components can be colored with the same palette. -/
def NatColorableOn {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ c : V → ℕ, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y

/-- A set with an edge across each nontrivial cut. -/
def ConnectedCutsOn {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ A : Set V, A ⊆ S → A.Nonempty → (S \ A).Nonempty →
    ∃ u ∈ A, ∃ v ∈ S \ A, G.Adj u v

/-- A walk between opposite sides of a cut crosses the cut. -/
theorem reachable_crosses_cut {V W : Type} (G : SimpleGraph V) (f : V → W) (A : Set W)
    {u v : V} (path : G.Reachable u v) (inside : f u ∈ A) (outside : f v ∉ A) :
    ∃ x y : V, f x ∈ A ∧ f y ∉ A ∧ G.Adj x y := by
  classical
  by_contra! closed
  have reach := (G.reachable_iff_reflTransGen u v).mp path
  apply outside
  clear path outside
  induction reach with
  | refl => exact inside
  | tail h adj ih =>
    by_contra no
    exact closed _ _ ih no adj

/-- A failure of countable colorability occurs in one connected
component of the induced graph, closed under taking neighbors inside S. -/
theorem bad_component_of_not_natColorable {V : Type} (G : SimpleGraph V) (S : Set V)
    (bad : ¬ NatColorableOn G S) :
    ∃ T : Set V, T ⊆ S ∧ T.Nonempty ∧ ConnectedCutsOn G T ∧ ¬ NatColorableOn G T ∧
      ∀ x ∈ T, ∀ y ∈ S, G.Adj x y → y ∈ T := by
  classical
  let H := G.induce S
  let part (k : H.ConnectedComponent) : Set V := (Subtype.val : S → V) '' k.supp
  have someBad : ∃ k : H.ConnectedComponent, ¬ NatColorableOn G (part k) := by
    by_contra! good
    choose col proper using good
    let color (x : V) := if hx : x ∈ S then col (H.connectedComponentMk ⟨x,hx⟩) x else 0
    apply bad
    refine ⟨color,?_⟩
    intro x hx y hy edge
    let a : S := ⟨x,hx⟩
    let b : S := ⟨y,hy⟩
    have e : H.Adj a b := edge
    have same : H.connectedComponentMk a = H.connectedComponentMk b :=
      SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj e
    have ax : x ∈ part (H.connectedComponentMk a) := ⟨a,rfl,rfl⟩
    have by' : y ∈ part (H.connectedComponentMk a) := ⟨b,same.symm,rfl⟩
    simpa [color,hx,hy,← same,a,b] using
      (proper (H.connectedComponentMk a) x ax y by' edge)
  obtain ⟨k,hk⟩ := someBad
  have sub : part k ⊆ S := fun _ h => by
    obtain ⟨a,_,rfl⟩ := h
    exact a.property
  obtain ⟨a,ha⟩ := k.nonempty_supp
  refine ⟨part k,sub,⟨a.val,a,ha,rfl⟩,?_,hk,?_⟩
  · intro A incl ⟨x,hx⟩ ⟨y,hy,ny⟩
    obtain ⟨xx,hxx,ex⟩ := incl hx
    obtain ⟨yy,hyy,ey⟩ := hy
    let f (z : k) : V := z.val.val
    let u : k := ⟨xx,hxx⟩
    let v : k := ⟨yy,hyy⟩
    have hu : f u ∈ A := by change xx.val ∈ A; rwa [ex]
    have hv : f v ∉ A := by change yy.val ∉ A; rwa [ey]
    obtain ⟨p,q,hp,hq,edge⟩ := reachable_crosses_cut k.toSimpleGraph f A
      ((SimpleGraph.ConnectedComponent.connected_toSimpleGraph k).preconnected u v) hu hv
    exact ⟨f p,hp,f q,⟨⟨q.val,q.property,rfl⟩,hq⟩,edge⟩
  · rintro x ⟨v,hv,rfl⟩ y hy adj
    let w : S := ⟨y,hy⟩
    have e : H.Adj v w := adj
    exact ⟨w,k.mem_supp_of_adj_mem_supp hv e,rfl⟩

/-- Giving a deleted vertex the new color zero extends an existing
natural-number coloring of its complement. -/
theorem natColorableOn_of_delete {V : Type} (G : SimpleGraph V) (S : Set V) (r : V)
    (good : NatColorableOn G (S \ {r})) : NatColorableOn G S := by
  classical
  obtain ⟨c,proper⟩ := good
  refine ⟨fun x => if x = r then 0 else c x + 1,?_⟩
  intro x hx y hy edge
  by_cases a : x = r <;> by_cases b : y = r
  · exact (edge.ne (a.trans b.symm)).elim
  · simp [a,b]
  · simp [a,b]
  · simpa [a,b] using proper x ⟨hx,a⟩ y ⟨hy,b⟩ edge

end OrdinalRay

#print axioms OrdinalRay.reachable_crosses_cut
#print axioms OrdinalRay.bad_component_of_not_natColorable
#print axioms OrdinalRay.natColorableOn_of_delete
