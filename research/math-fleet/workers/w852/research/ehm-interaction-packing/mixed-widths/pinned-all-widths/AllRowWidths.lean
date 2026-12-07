module
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Set.Countable
public import Mathlib.Order.WellFounded
public import Mathlib.Order.Zorn
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
public import Mathlib.SetTheory.Cardinal.Pigeonhole
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.GCongr
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Set.Finite.Lattice
public section
namespace OrdinalRay

universe u

def HasRay {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ f : ℕ → V, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))

end OrdinalRay

#print axioms OrdinalRay.HasRay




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


namespace OrdinalRay

open Set SimpleGraph

/-- The vertices of an induced connected component, as an ambient set. -/
def inducedComponentSet {V : Type} (G : SimpleGraph V) (S : Set V)
    (k : (G.induce S).ConnectedComponent) : Set V := (Subtype.val : S → V) '' k.supp

/-- Induced components are closed under neighbors in the original region
and have an edge across each of their nontrivial cuts. -/
theorem inducedComponentSet_properties {V : Type} (G : SimpleGraph V) (S : Set V)
    (k : (G.induce S).ConnectedComponent) :
    inducedComponentSet G S k ⊆ S ∧ (inducedComponentSet G S k).Nonempty ∧
    ConnectedCutsOn G (inducedComponentSet G S k) ∧
    ∀ x ∈ inducedComponentSet G S k, ∀ y ∈ S, G.Adj x y → y ∈ inducedComponentSet G S k := by
  classical
  let H := G.induce S
  let part := inducedComponentSet G S
  have sub : part k ⊆ S := fun _ h => by
    obtain ⟨a,_,rfl⟩ := h
    exact a.property
  obtain ⟨a,ha⟩ := k.nonempty_supp
  refine ⟨sub,⟨a.val,a,ha,rfl⟩,?_,?_⟩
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

/-- A property can be assembled independently on the components of a set. -/
def ClosedUnderComponents {V : Type} (G : SimpleGraph V) (P : Set V → Prop) : Prop :=
  ∀ S : Set V, (∀ k : (G.induce S).ConnectedComponent, P (inducedComponentSet G S k)) → P S

private theorem component_failure {V : Type} (G : SimpleGraph V) (P : Set V → Prop)
    (components : ClosedUnderComponents G P) (S : Set V) (bad : ¬ P S) :
    ∃ T : Set V, T ⊆ S ∧ T.Nonempty ∧ ConnectedCutsOn G T ∧ ¬ P T ∧
      ∀ x ∈ T, ∀ y ∈ S, G.Adj x y → y ∈ T := by
  classical
  obtain ⟨k,hk⟩ := not_forall.mp (fun all => bad (components S all))
  obtain ⟨hs,hn,hc,he⟩ := inducedComponentSet_properties G S k
  exact ⟨_,hs,hn,hc,hk,he⟩

private structure InductionRegion {V : Type} (G : SimpleGraph V) (P : Set V → Prop) where
  carrier : Set V
  root : V
  mem : root ∈ carrier
  cuts : ConnectedCutsOn G carrier
  bad : ¬ P carrier

private theorem nextInductionRegion {V : Type} (G : SimpleGraph V) (P : Set V → Prop)
    (components : ClosedUnderComponents G P) (restore : ∀ (S : Set V) (v : V), P (S \ {v}) → P S)
    (s : InductionRegion G P) :
    ∃ t : InductionRegion G P, t.carrier ⊆ s.carrier ∧ s.root ∉ t.carrier ∧ G.Adj s.root t.root := by
  classical
  let U := s.carrier \ {s.root}
  have bad : ¬ P U := fun good => s.bad (restore _ _ good)
  obtain ⟨T,sub,nonempty,connected,stillBad,closed⟩ := component_failure G P components U bad
  have subS : T ⊆ s.carrier := fun x hx => (sub hx).1
  have outside : s.root ∉ T := fun h => (sub h).2 rfl
  obtain ⟨y,hy,z,⟨hz,zo⟩,edge⟩ := s.cuts T subS nonempty ⟨s.root,s.mem,outside⟩
  have eq : z = s.root := by
    by_contra ne
    exact zo (closed y hy z ⟨hz,ne⟩ edge)
  exact ⟨⟨T,y,hy,connected,stillBad⟩,subS,outside,eq ▸ edge.symm⟩

/-- Every failure of a property closed under component assembly and restoration of one vertex gives an infinite ray in the ambient graph. -/
theorem hasRay_of_component_induction_failure {V : Type} (G : SimpleGraph V) (P : Set V → Prop)
    (components : ClosedUnderComponents G P) (restore : ∀ (S : Set V) (v : V), P (S \ {v}) → P S)
    (U : Set V) (bad : ¬ P U) : HasRay G := by
  classical
  obtain ⟨S,_,⟨r,hr⟩,connected,regionBad,_⟩ := component_failure G P components U bad
  let initial : InductionRegion G P := ⟨S,r,hr,connected,regionBad⟩
  let next (s : InductionRegion G P) := (nextInductionRegion G P components restore s).choose
  let seq : ℕ → InductionRegion G P := fun n => next^[n] initial
  have succ (n : ℕ) : seq (n+1) = next (seq n) := Function.iterate_succ_apply' _ _ _
  have step (n : ℕ) : (seq (n+1)).carrier ⊆ (seq n).carrier ∧
      (seq n).root ∉ (seq (n+1)).carrier ∧ G.Adj (seq n).root (seq (n+1)).root := by
    rw [succ]
    exact (nextInductionRegion G P components restore (seq n)).choose_spec
  have nested : Antitone (fun n => (seq n).carrier) := antitone_nat_of_succ_le (fun n => (step n).1)
  have distinct (m n : ℕ) (lt : m < n) : (seq m).root ≠ (seq n).root := by
    intro eq
    apply (step m).2.1
    rw [eq]
    exact nested (show m+1 ≤ n from lt) (seq n).mem
  refine ⟨fun n => (seq n).root,?_,fun n => (step n).2.2⟩
  intro m n eq
  exact le_antisymm (le_of_not_gt (fun gt => distinct n m gt eq.symm))
    (le_of_not_gt (fun lt => distinct m n lt eq))

/-- Structural induction on every subset of an arbitrary rayless graph.
The cases are a single restored vertex and the union of connected components. -/
theorem rayless_component_induction {V : Type} (G : SimpleGraph V) (rayless : ¬ HasRay G)
    (P : Set V → Prop) (components : ClosedUnderComponents G P)
    (restore : ∀ (S : Set V) (v : V), P (S \ {v}) → P S) (S : Set V) : P S := by
  by_contra bad
  exact rayless (hasRay_of_component_induction_failure G P components restore S bad)

end OrdinalRay

#print axioms OrdinalRay.inducedComponentSet_properties
#print axioms OrdinalRay.hasRay_of_component_induction_failure
#print axioms OrdinalRay.rayless_component_induction


namespace OrdinalRay

open Set Cardinal SimpleGraph
open scoped Cardinal

/-- An edge of a rayless graph belongs to a finite list at one of its endpoints.
This proof pastes finite lists over components. Restoring a vertex adds one name
to each previously constructed list. -/
theorem finite_edge_lists_of_rayless {V : Type} (G : SimpleGraph V) (rayless : ¬ HasRay G) :
    ∃ F : V → Finset V, ∀ x y, G.Adj x y → y ∈ F x ∨ x ∈ F y := by
  classical
  let P (S : Set V) := ∃ F : V → Finset V,
    ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → y ∈ F x ∨ x ∈ F y
  have components : ClosedUnderComponents G P := by
    intro S good
    choose F cover using good
    let H := G.induce S
    let f (x : V) := if hx : x ∈ S then F (H.connectedComponentMk ⟨x,hx⟩) x else ∅
    refine ⟨f,?_⟩
    intro x hx y hy edge
    let a : S := ⟨x,hx⟩
    let b : S := ⟨y,hy⟩
    have same := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (show H.Adj a b from edge)
    have ax : x ∈ inducedComponentSet G S (H.connectedComponentMk a) := ⟨a,rfl,rfl⟩
    have by' : y ∈ inducedComponentSet G S (H.connectedComponentMk a) := ⟨b,same.symm,rfl⟩
    have fx : f x = F (H.connectedComponentMk a) x := by simp [f,hx,a]
    have fy : f y = F (H.connectedComponentMk b) y := by simp [f,hy,b]
    rw [fx,fy,← same]
    exact cover (H.connectedComponentMk a) x ax y by' edge
  have restore (S : Set V) (v : V) (ih : P (S \ {v})) : P S := by
    obtain ⟨F,cover⟩ := ih
    refine ⟨fun x => insert v (F x),?_⟩
    intro x hx y hy edge
    by_cases xv : x = v
    · exact Or.inr (by simp [xv])
    by_cases yv : y = v
    · exact Or.inl (by simp [yv])
    exact (cover x ⟨hx,xv⟩ y ⟨hy,yv⟩ edge).imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem
  obtain ⟨F,cover⟩ := rayless_component_induction G rayless P components restore Set.univ
  exact ⟨F,fun x y => cover x trivial y trivial⟩

end OrdinalRay
#print axioms OrdinalRay.finite_edge_lists_of_rayless


namespace OrdinalRay

open Set Ordinal SimpleGraph

/-- Two distinct rows interact when an edge of the original graph runs
between them. The vertices witnessing different interactions may differ. -/
def rowInteraction {I V : Type} (G : SimpleGraph (I ×ₗ V)) : SimpleGraph I where
  Adj i j := i ≠ j ∧ ∃ x y : V, G.Adj (toLex (i,x)) (toLex (j,y))
  symm := ⟨fun _ _ ⟨ne, x, y, edge⟩ => ⟨ne.symm, y, x, edge.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end OrdinalRay

namespace OrdinalRay
open Cardinal Set
open scoped Cardinal

theorem mk_iUnion_le_infinite_cardinal {I X : Type} {κ : Cardinal.{0}} (infinite : ℵ₀ ≤ κ) (bound : #I ≤ κ) (S : I → Set X)
    (pieces : ∀ i, #(S i) ≤ κ) : #(⋃ i, S i) ≤ κ := by
  have upper : (⨆ i, #(S i)) ≤ κ := ciSup_le' pieces
  exact (Cardinal.mk_iUnion_le S).trans (calc
    #I * (⨆ i, #(S i)) ≤ κ * κ := by gcongr
    _ = κ := Cardinal.mul_eq_self infinite)


end OrdinalRay


namespace OrdinalRay

open Cardinal Set
open scoped Cardinal

/-- If lists of size at most κ cover every pair in one direction, the whole
set has size at most κ⁺.  No regularity assumption on κ is needed. -/
theorem small_pair_lists_cardinal_bound {I : Type} {κ : Cardinal.{0}}
    (infinite : ℵ₀ ≤ κ) (S : I → Set I) (small : ∀ i, #(S i) ≤ κ)
    (covers : ∀ i j, i ≠ j → j ∈ S i ∨ i ∈ S j) : #I ≤ Order.succ κ := by
  classical
  by_contra! large
  let K := (Order.succ κ).ord.ToType
  have size : #K = Order.succ κ := by simp [K]
  have gap : κ < Order.succ κ := Order.lt_succ κ
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 (size.le.trans large.le)
  let U : Set I := Set.range e ∪ ⋃ k : K, S (e k)
  have urange : #(Set.range e) = Order.succ κ := (Cardinal.mk_range_eq _ e.injective).trans size
  have usize : #U ≤ Order.succ κ := (Cardinal.mk_union_le _ _).trans (calc
    #(Set.range e) + #(⋃ k : K, S (e k)) ≤ Order.succ κ + Order.succ κ :=
      add_le_add urange.le (mk_iUnion_le_infinite_cardinal (infinite.trans gap.le)
        size.le _ (fun k => (small (e k)).trans gap.le))
    _ = _ := Cardinal.add_eq_self (infinite.trans gap.le))
  obtain ⟨x,hx⟩ : ∃ x : I, x ∉ U := by
    by_contra! full
    have eq : U = Set.univ := Set.eq_univ_of_forall full
    rw [eq, Cardinal.mk_univ] at usize
    exact large.not_ge usize
  have incl : Set.range e ⊆ S x := by
    rintro _ ⟨k,rfl⟩
    have ne : e k ≠ x := fun eq => hx (Or.inl ⟨k,eq⟩)
    exact (covers (e k) x ne).resolve_left (fun h => hx (Or.inr (Set.mem_iUnion.mpr ⟨k,h⟩)))
  exact gap.not_ge (urange.symm.le.trans ((Cardinal.mk_le_mk_of_subset incl).trans (small x)))

end OrdinalRay

#print axioms OrdinalRay.small_pair_lists_cardinal_bound


namespace OrdinalRay

open Cardinal Set SimpleGraph
open scoped Cardinal

/-- Finite vertex lists witnessing raylessness project to row lists of size at most κ. -/
theorem row_interaction_small_lists {I V : Type} {κ : Cardinal.{0}}
    (infinite : ℵ₀ ≤ κ) (width : #V ≤ κ) (G : SimpleGraph (I ×ₗ V))
    (rayless : ¬ HasRay G) :
    ∃ T : I → Set I, (∀ i, #(T i) ≤ κ) ∧
      ∀ i j, (rowInteraction G).Adj i j → j ∈ T i ∨ i ∈ T j := by
  classical
  obtain ⟨F,cover⟩ := finite_edge_lists_of_rayless G rayless
  let part (i : I) (v : V) : Set I :=
    (fun z : I ×ₗ V => (ofLex z).1) '' (F (toLex (i,v)) : Set (I ×ₗ V))
  let T (i : I) := ⋃ v : V, part i v
  have tsmall (i : I) : #(T i) ≤ κ := by
    apply mk_iUnion_le_infinite_cardinal infinite width
    intro v
    exact Cardinal.mk_image_le.trans
      ((Cardinal.lt_aleph0_iff_set_finite.mpr (F (toLex (i,v))).finite_toSet).le.trans infinite)
  refine ⟨T,tsmall,?_⟩
  rintro i j ⟨_,v,w,adj⟩
  rcases cover _ _ adj with h | h
  · exact Or.inl (Set.mem_iUnion.mpr ⟨v,toLex (j,w),h,rfl⟩)
  · exact Or.inr (Set.mem_iUnion.mpr ⟨w,toLex (i,v),h,rfl⟩)

/-- Bound the size of every clique of interacting rows, allowing arbitrary
degrees in the original rayless graph and singular row widths. -/
theorem interacting_clique_cardinal_bound {I V : Type} {κ : Cardinal.{0}}
    (infinite : ℵ₀ ≤ κ) (width : #V ≤ κ) (G : SimpleGraph (I ×ₗ V))
    (rayless : ¬ HasRay G) (J : Set I) (clique : (rowInteraction G).IsClique J) :
    #J ≤ Order.succ κ := by
  obtain ⟨T,tsmall,cover⟩ := row_interaction_small_lists infinite width G rayless
  let S (i : J) : Set J := Subtype.val ⁻¹' T i.val
  have small (i : J) : #(S i) ≤ κ := by
    let e : S i ↪ T i.val := ⟨fun z => ⟨z.val.val,z.property⟩,
      fun x y eq => Subtype.ext (Subtype.ext (congrArg (fun z : T i.val => z.val) eq))⟩
    exact ((Cardinal.le_def _ _).2 ⟨e⟩).trans (tsmall i)
  apply small_pair_lists_cardinal_bound infinite S small
  intro i j ne
  exact cover i j (clique i.property j.property (fun eq => ne (Subtype.ext eq)))

end OrdinalRay

#print axioms OrdinalRay.row_interaction_small_lists
#print axioms OrdinalRay.interacting_clique_cardinal_bound


namespace OrdinalRay

open SimpleGraph Set

/-- Every leaf has at most one possible center. The guard chooses which branches to keep. -/
def guardedRowStars {I A : Type} (owner : I → A → I) (guard : I → I → Prop) :
    SimpleGraph (I ×ₗ Option A) where
  Adj p q :=
    ((ofLex p).2 = none ∧ ∃ t, (ofLex q).2 = some t ∧ owner (ofLex q).1 t = (ofLex p).1 ∧ guard (ofLex p).1 (ofLex q).1) ∨
    ((ofLex q).2 = none ∧ ∃ t, (ofLex p).2 = some t ∧ owner (ofLex p).1 t = (ofLex q).1 ∧ guard (ofLex q).1 (ofLex p).1)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro p h
    rcases h with ⟨noneAt,t,someAt,_,_⟩ | ⟨noneAt,t,someAt,_,_⟩ <;> cases noneAt.symm.trans someAt⟩

theorem guardedRowStars_rayless {I A : Type} (owner : I → A → I) (guard : I → I → Prop) :
    ¬ HasRay (guardedRowStars owner guard) := by
  let G := guardedRowStars owner guard
  have leaf {i : I} {n : A} {p : I ×ₗ Option A} (h : G.Adj (toLex (i,some n)) p) :
      p = toLex (owner i n,none) := by
    rcases h with ⟨bad,_⟩ | ⟨center,t,eq,tag,_⟩
    · cases bad
    · have ht : n = t := Option.some.inj eq
      subst t
      apply ofLex.injective
      exact Prod.ext tag.symm center
  rintro ⟨f,inj,edge⟩
  have center (k : ℕ) : (ofLex (f (k+1))).2 = none := by
    cases h : (ofLex (f (k+1))).2 with
    | none => rfl
    | some n =>
      have eq : f (k+1) = toLex ((ofLex (f (k+1))).1,some n) := by
        apply ofLex.injective
        exact Prod.ext rfl h
      have before := leaf (eq ▸ (edge k).symm)
      have after := leaf (eq ▸ edge (k+1))
      exact False.elim ((by omega : k ≠ k+2) (inj (before.trans after.symm)))
  have both := edge 1
  rcases both with ⟨_,t,h,_,_⟩ | ⟨_,t,h,_,_⟩
  · have no := (center 1).symm.trans h
    cases no
  · have no := (center 0).symm.trans h
    cases no

/-- Each owned address in a later row is eligible for its earlier row's star. -/
def earlierRowStars {I A : Type} [LinearOrder I] (owner : I → A → I) :
    SimpleGraph (I ×ₗ Option A) := guardedRowStars owner (· < ·)

theorem earlierRowStars_rayless {I A : Type} [LinearOrder I] (owner : I → A → I) :
    ¬ HasRay (earlierRowStars owner) := guardedRowStars_rayless owner (· < ·)

/-- A separate address for every predecessor suffices to realize all crossings. -/
theorem complete_interactions_of_predecessor_embeddings {I A : Type} [LinearOrder I]
    (encode : ∀ j : I, ∃ e : Set.Iio j → A, Function.Injective e) :
    ∃ G : SimpleGraph (I ×ₗ Option A), ¬ HasRay G ∧
      ∀ i j : I, i ≠ j → ∃ x y : Option A, G.Adj (toLex (i,x)) (toLex (j,y)) := by
  classical
  choose e injective using encode
  let owner (j : I) (n : A) := if h : ∃ a : Set.Iio j, e j a = n then h.choose.val else j
  have hit {i j : I} (lt : i < j) : ∃ n : A, owner j n = i := by
    let a : Set.Iio j := ⟨i,lt⟩
    have h : ∃ b : Set.Iio j, e j b = e j a := ⟨a,rfl⟩
    refine ⟨e j a,?_⟩
    unfold owner
    split
    next h' => exact congrArg Subtype.val (injective j h'.choose_spec)
    next no => exact (no h).elim
  let G := earlierRowStars owner
  have joined (i j : I) (lt : i < j) : ∃ x y : Option A, G.Adj (toLex (i,x)) (toLex (j,y)) := by
    obtain ⟨n,hn⟩ := hit lt
    exact ⟨none,some n,Or.inl ⟨rfl,n,rfl,hn,lt⟩⟩
  refine ⟨G,earlierRowStars_rayless owner,?_⟩
  intro i j ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact joined i j lt
  · obtain ⟨x,y,h⟩ := joined j i gt
    exact ⟨y,x,h.symm⟩

/-- Countable predecessor sets suffice to build a rayless graph on countable rows. -/
theorem countable_row_complete_interactions {I : Type} [LinearOrder I]
    (small : ∀ i : I, Countable (Set.Iio i)) :
    ∃ G : SimpleGraph (I ×ₗ Option ℕ), ¬ HasRay G ∧
      ∀ i j : I, i ≠ j → ∃ x y : Option ℕ, G.Adj (toLex (i,x)) (toLex (j,y)) :=
  complete_interactions_of_predecessor_embeddings (fun j => (small j).exists_injective_nat)

end OrdinalRay

#print axioms OrdinalRay.guardedRowStars
#print axioms OrdinalRay.guardedRowStars_rayless
#print axioms OrdinalRay.earlierRowStars
#print axioms OrdinalRay.earlierRowStars_rayless
#print axioms OrdinalRay.complete_interactions_of_predecessor_embeddings
#print axioms OrdinalRay.countable_row_complete_interactions


namespace OrdinalRay

open Cardinal Ordinal Set
open scoped Cardinal

/-- The successor bound for pairwise interacting rows is attained by a star forest.
The address type has cardinal κ and each row consists of those addresses and a center. -/
theorem successor_rows_complete_interactions (κ : Cardinal.{0}) :
    ∃ G : SimpleGraph ((Order.succ κ).ord.ToType ×ₗ Option κ.ord.ToType), ¬ HasRay G ∧
      ∀ i j : (Order.succ κ).ord.ToType, i ≠ j → ∃ x y : Option κ.ord.ToType,
        G.Adj (toLex (i,x)) (toLex (j,y)) := by
  apply complete_interactions_of_predecessor_embeddings
  intro i
  have size : #((Order.succ κ).ord.ToType) = Order.succ κ := by simp
  have lt : #(Set.Iio i) < Order.succ κ :=
    (Cardinal.mk_Iio_lt i (by change (#((Order.succ κ).ord.ToType)).ord =
      typeLT (Order.succ κ).ord.ToType; simp)).trans_eq size
  have le : #(Set.Iio i) ≤ #(κ.ord.ToType) := by
    simpa only [Cardinal.mk_toType,Cardinal.card_ord] using (Order.lt_succ_iff.mp lt)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 le
  exact ⟨e,e.injective⟩

theorem infinite_cardinal_star_row_width {κ : Cardinal.{0}} (infinite : ℵ₀ ≤ κ) :
    #(Option κ.ord.ToType) = κ := by
  rw [Cardinal.mk_option]
  simpa using Cardinal.add_one_eq infinite

end OrdinalRay

#print axioms OrdinalRay.successor_rows_complete_interactions
#print axioms OrdinalRay.infinite_cardinal_star_row_width



namespace OrdinalRay

open Cardinal SimpleGraph Set
open scoped Cardinal

/-- Exact criterion for realizing all crossings on rows of a prescribed
infinite cardinal size, with arbitrary fixed index and vertex types. -/
theorem rayless_complete_rows_iff {I V : Type} (infinite : ℵ₀ ≤ #V) :
    (∃ G : SimpleGraph (I ×ₗ V), ¬ HasRay G ∧
      ∀ i j : I, i ≠ j → ∃ x y : V, G.Adj (toLex (i,x)) (toLex (j,y))) ↔
      #I ≤ Order.succ (#V) := by
  classical
  constructor
  · rintro ⟨G,rayless,cross⟩
    have clique : (rowInteraction G).IsClique Set.univ := by
      intro i _ j _ ne
      exact ⟨ne,cross i j ne⟩
    simpa only [Cardinal.mk_univ] using
      interacting_clique_cardinal_bound infinite le_rfl G rayless Set.univ clique
  · intro bound
    let κ := #V
    let U := (Order.succ κ).ord.ToType
    let A := Option κ.ord.ToType
    have ucard : #U = Order.succ κ := by simp [U]
    obtain ⟨e⟩ := (Cardinal.le_def _ _).1 (bound.trans ucard.ge)
    obtain ⟨d⟩ : Nonempty (V ≃ A) := Cardinal.eq.mp
      (infinite_cardinal_star_row_width infinite).symm
    obtain ⟨H,rayless,cross⟩ := successor_rows_complete_interactions κ
    let f (z : I ×ₗ V) : U ×ₗ A := toLex (e (ofLex z).1,d (ofLex z).2)
    have inj : Function.Injective f := by
      intro x y eq
      apply ofLex.injective
      exact Prod.ext (e.injective (congrArg (fun z : U ×ₗ A => (ofLex z).1) eq))
        (d.injective (congrArg (fun z : U ×ₗ A => (ofLex z).2) eq))
    refine ⟨H.comap f,?_,?_⟩
    · rintro ⟨p,distinct,edges⟩
      exact rayless ⟨f ∘ p,inj.comp distinct,edges⟩
    · intro i j ne
      obtain ⟨x,y,edge⟩ := cross (e i) (e j) (fun eq => ne (e.injective eq))
      refine ⟨d.symm x,d.symm y,?_⟩
      change H.Adj (toLex (e i,d (d.symm x))) (toLex (e j,d (d.symm y)))
      simpa only [Equiv.apply_symm_apply] using edge

end OrdinalRay

#print axioms OrdinalRay.rayless_complete_rows_iff



namespace OrdinalRay

open Cardinal SimpleGraph Set
open scoped Cardinal

/-- Any graph whose edges are covered by lists of at most one row-width
can be represented exactly as the row interactions of a star forest. -/
theorem guarded_star_representation {I V : Type} (H : SimpleGraph I) (T : I → Set I)
    (small : ∀ i, #(T i) ≤ #V) (cover : ∀ i j, H.Adj i j → j ∈ T i ∨ i ∈ T j) :
    ∃ owner : I → V → I, rowInteraction (guardedRowStars owner H.Adj) = H := by
  classical
  let e (i : I) : T i ↪ V := Classical.choice ((Cardinal.le_def _ _).1 (small i))
  let owner (i : I) (v : V) := if h : ∃ j : T i, e i j = v then h.choose.val else i
  have hit (i j : I) (h : j ∈ T i) : ∃ v : V, owner i v = j := by
    let a : T i := ⟨j,h⟩
    have yes : ∃ b : T i, e i b = e i a := ⟨a,rfl⟩
    refine ⟨e i a,?_⟩
    unfold owner
    split
    next h => exact congrArg Subtype.val ((e i).injective h.choose_spec)
    next no => exact (no yes).elim
  let G := guardedRowStars owner H.Adj
  have one {i j : I} (h : j ∈ T i) (adj : H.Adj i j) : (rowInteraction G).Adj i j := by
    obtain ⟨v,hv⟩ := hit i j h
    exact ⟨adj.ne,some v,none,Or.inr ⟨rfl,v,rfl,hv,adj.symm⟩⟩
  refine ⟨owner,?_⟩
  ext i j
  constructor
  · rintro ⟨_,x,y,edge⟩
    rcases edge with ⟨_,v,_,_,adj⟩ | ⟨_,v,_,_,adj⟩
    · exact adj
    · exact adj.symm
  · intro adj
    exact (cover i j adj).elim (fun h => one h adj) (fun h => (one h adj.symm).symm)

/-- Exact characterization of the graphs which occur on prescribed rows of
infinite width. The condition only refers to sets of indices of rows. -/
theorem rayless_row_interaction_iff {I V : Type} (infinite : ℵ₀ ≤ #V) (H : SimpleGraph I) :
    (∃ G : SimpleGraph (I ×ₗ V), ¬ HasRay G ∧ rowInteraction G = H) ↔
      ∃ T : I → Set I, (∀ i, #(T i) ≤ #V) ∧
        ∀ i j, H.Adj i j → j ∈ T i ∨ i ∈ T j := by
  classical
  constructor
  · rintro ⟨G,rayless,rfl⟩
    exact row_interaction_small_lists infinite le_rfl G rayless
  · rintro ⟨T,small,cover⟩
    obtain ⟨owner,exactGraph⟩ := guarded_star_representation H T small cover
    let K := guardedRowStars owner H.Adj
    have same : #(Option V) = #V := by
      rw [Cardinal.mk_option]
      exact Cardinal.add_one_eq infinite
    obtain ⟨d⟩ : Nonempty (V ≃ Option V) := Cardinal.eq.mp same.symm
    let f (z : I ×ₗ V) : I ×ₗ Option V := toLex ((ofLex z).1,d (ofLex z).2)
    have inj : Function.Injective f := by
      intro x y eq
      apply ofLex.injective
      exact Prod.ext (congrArg (fun z : I ×ₗ Option V => (ofLex z).1) eq)
        (d.injective (congrArg (fun z : I ×ₗ Option V => (ofLex z).2) eq))
    refine ⟨K.comap f,?_,?_⟩
    · rintro ⟨p,distinct,edges⟩
      exact guardedRowStars_rayless owner H.Adj ⟨f ∘ p,inj.comp distinct,edges⟩
    · calc
        _ = rowInteraction K := by
          ext i j
          constructor
          · rintro ⟨ne,v,w,adj⟩
            exact ⟨ne,d v,d w,adj⟩
          · rintro ⟨ne,v,w,adj⟩
            refine ⟨ne,d.symm v,d.symm w,?_⟩
            change K.Adj (toLex (i,d (d.symm v))) (toLex (j,d (d.symm w)))
            simpa only [Equiv.apply_symm_apply] using adj
        _ = H := exactGraph

/-- Every graph on the prescribed index set is realizable at infinite row
width κ exactly up to the sharp successor bound for complete interactions. -/
theorem all_row_graphs_realizable_iff {I V : Type} (infinite : ℵ₀ ≤ #V) :
    (∀ H : SimpleGraph I, ∃ G : SimpleGraph (I ×ₗ V), ¬ HasRay G ∧ rowInteraction G = H) ↔
      #I ≤ Order.succ (#V) := by
  constructor
  · intro all
    obtain ⟨G,rayless,full⟩ := all ⊤
    apply (rayless_complete_rows_iff infinite).mp
    refine ⟨G,rayless,?_⟩
    intro i j ne
    have edge : (rowInteraction G).Adj i j := by simpa only [full] using
      (show (⊤ : SimpleGraph I).Adj i j from ne)
    exact edge.2
  · intro bound H
    obtain ⟨G,rayless,full⟩ := (rayless_complete_rows_iff infinite).mpr bound
    obtain ⟨T,small,cover⟩ := row_interaction_small_lists infinite le_rfl G rayless
    apply (rayless_row_interaction_iff infinite H).mpr
    exact ⟨T,small,fun i j adj => cover i j ⟨adj.ne,full i j adj.ne⟩⟩

end OrdinalRay

#print axioms OrdinalRay.guarded_star_representation
#print axioms OrdinalRay.rayless_row_interaction_iff

#print axioms OrdinalRay.all_row_graphs_realizable_iff



namespace OrdinalRay

open Cardinal Set
open scoped Cardinal

/-- A set mapping with uniformly bounded images has small forward-closed
neighborhoods around individual points, even at singular bounds. -/
theorem small_forward_closed_envelope {I : Type} {κ : Cardinal.{0}} (infinite : ℵ₀ ≤ κ)
    (T : I → Set I) (small : ∀ i, #(T i) ≤ κ) (x : I) :
    ∃ B : Set I, x ∈ B ∧ #B ≤ κ ∧ ∀ i ∈ B, T i ⊆ B := by
  let level : ℕ → Set I := Nat.rec {x} (fun _ D => ⋃ i : D, T i.val)
  have sizes (n : ℕ) : #(↥(level n)) ≤ κ := by
    induction n with
    | zero =>
      change #({x} : Set I) ≤ κ
      rw [Cardinal.mk_singleton]
      exact Cardinal.one_lt_aleph0.le.trans infinite
    | succ n ih => exact mk_iUnion_le_infinite_cardinal infinite ih _ (fun i => small i.val)
  refine ⟨⋃ n, level n,Set.mem_iUnion.mpr ⟨0,Set.mem_singleton x⟩,
    mk_iUnion_le_infinite_cardinal infinite (by simpa only [Cardinal.mk_nat] using infinite) level sizes,?_⟩
  intro i hi j hj
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hi
  exact Set.mem_iUnion.mpr ⟨n+1,Set.mem_iUnion.mpr ⟨⟨i,hn⟩,hj⟩⟩

/-- A block of size at most κ can be given distinct colors outside any set
of at most κ forbidden colors from a larger palette. -/
theorem embed_outside_small_palette {B C : Type} {κ : Cardinal.{0}} (infinite : ℵ₀ ≤ κ)
    (block : #B ≤ κ) (palette : κ < #C) (F : Set C) (small : #F ≤ κ) :
    Nonempty (B ↪ ↥(Fᶜ : Set C)) := by
  apply (Cardinal.le_def _ _).1
  by_contra! few
  have cov : #C ≤ #F + #(Fᶜ : Set C) := by
    simpa only [Set.union_compl_self,Cardinal.mk_univ] using
      (Cardinal.mk_union_le F (Fᶜ : Set C))
  exact palette.not_ge (cov.trans ((add_le_add small (few.le.trans block)).trans
    (Cardinal.add_eq_self infinite).le))

end OrdinalRay

#print axioms OrdinalRay.small_forward_closed_envelope
#print axioms OrdinalRay.embed_outside_small_palette


namespace OrdinalRay

open Cardinal Set SimpleGraph
open scoped Cardinal

/-- Bounded endpoint lists give a coloring from any palette strictly larger
than the common infinite list bound. -/
theorem coloring_of_bounded_edge_lists {I C : Type} {κ : Cardinal.{0}}
    (infinite : ℵ₀ ≤ κ) (palette : κ < #C) (H : SimpleGraph I) (T : I → Set I)
    (small : ∀ i, #(T i) ≤ κ) (cover : ∀ i j, H.Adj i j → j ∈ T i ∨ i ∈ T j) :
    ∃ c : I → C, ∀ i j, H.Adj i j → c i ≠ c j := by
  classical
  let agree (p q : I × C) := (p.1 = q.1 → p.2 = q.2) ∧ (H.Adj p.1 q.1 → p.2 ≠ q.2)
  have refl (p : I × C) : agree p p := ⟨fun _ => rfl,fun h => (h.ne rfl).elim⟩
  have sym {p q : I × C} (h : agree p q) : agree q p :=
    ⟨fun eq => (h.1 eq.symm).symm,fun adj => (h.2 adj.symm).symm⟩
  let ok (P : Set (I × C)) := P.Pairwise agree ∧
    ∀ p ∈ P, ∀ j ∈ T p.1, ∃ c, (j,c) ∈ P
  obtain ⟨P,good,maximal⟩ := zorn_subset {P | ok P} (by
    intro D allow chain
    refine ⟨⋃₀ D,⟨(pairwise_sUnion chain.directedOn).mpr (fun p hp => (allow hp).1),?_⟩,
      fun p hp => subset_sUnion_of_mem hp⟩
    intro p hp j hj
    obtain ⟨A,hA,pa⟩ := mem_sUnion.mp hp
    obtain ⟨c,hc⟩ := (allow hA).2 p pa j hj
    exact ⟨c,mem_sUnion.mpr ⟨A,hA,hc⟩⟩)
  have old {p q : I × C} (hp : p ∈ P) (hq : q ∈ P) : agree p q := by
    by_cases eq : p = q
    · exact eq ▸ refl p
    · exact good.1 hp hq eq
  let D : Set I := {i | ∃ c, (i,c) ∈ P}
  have oldD {p : I × C} (hp : p ∈ P) : p.1 ∈ D := ⟨p.2,hp⟩
  have closedD {i : I} (hi : i ∈ D) : T i ⊆ D := by
    obtain ⟨c,hc⟩ := hi
    exact good.2 (i,c) hc
  have filled : ∀ x, x ∈ D := by
    intro x
    by_contra missing
    obtain ⟨B,xb,bs,closedB⟩ := small_forward_closed_envelope infinite T small x
    let N := B \ D
    let F := Prod.snd '' {p : I × C | p ∈ P ∧ p.1 ∈ B}
    have fs : #F ≤ κ := by
      let A := {p : I × C | p ∈ P ∧ p.1 ∈ B}
      let e : A ↪ B := ⟨fun p => ⟨p.val.1,p.property.2⟩,by
        intro p q eq
        have xy := congrArg (fun i : B => i.val) eq
        exact Subtype.ext (Prod.ext xy ((old p.property.1 q.property.1).1 xy))⟩
      exact Cardinal.mk_image_le.trans (((Cardinal.le_def _ _).2 ⟨e⟩).trans bs)
    obtain ⟨e⟩ := embed_outside_small_palette infinite
      ((Cardinal.mk_le_mk_of_subset (show N ⊆ B from fun _ h => h.1)).trans bs) palette F fs
    let tag (n : N) : I × C := (n.val,(e n).val)
    let Q := P ∪ Set.range tag
    have mix {p : I × C} (hp : p ∈ P) (n : N) : agree p (tag n) := by
      have pd := oldD hp
      constructor
      · intro eq
        change p.1 = n.val at eq
        exact (n.property.2 (eq ▸ pd)).elim
      · intro edge eq
        have inside : p.1 ∈ B := by
          rcases cover p.1 n.val edge with toNew | toOld
          · exact (n.property.2 (closedD pd toNew)).elim
          · exact closedB n.val n.property.1 toOld
        exact (e n).property ⟨p,⟨hp,inside⟩,eq⟩
    have enlarged : ok Q := by
      constructor
      · intro p hp q hq _
        rcases hp with hp | ⟨n,rfl⟩ <;> rcases hq with hq | ⟨m,rfl⟩
        · exact old hp hq
        · exact mix hp m
        · exact sym (mix hq n)
        · constructor
          · intro eq
            exact congrArg (fun k : N => (e k).val) (Subtype.ext eq)
          · intro edge eq
            exact edge.ne (congrArg Subtype.val (e.injective (Subtype.ext eq)))
      · intro p hp j hj
        rcases hp with hp | ⟨n,rfl⟩
        · obtain ⟨c,hc⟩ := good.2 p hp j hj
          exact ⟨c,Or.inl hc⟩
        · by_cases h : j ∈ D
          · obtain ⟨c,hc⟩ := h
            exact ⟨c,Or.inl hc⟩
          · let m : N := ⟨j,closedB n.val n.property.1 hj,h⟩
            exact ⟨(e m).val,Or.inr ⟨m,rfl⟩⟩
    let n : N := ⟨x,xb,missing⟩
    have back : Q ⊆ P := maximal enlarged (fun _ hp => Or.inl hp)
    exact missing (oldD (back (show tag n ∈ Q from Or.inr ⟨n,rfl⟩)))
  choose c picked using filled
  exact ⟨c,fun i j edge => (old (picked i) (picked j)).2 edge⟩

end OrdinalRay

#print axioms OrdinalRay.coloring_of_bounded_edge_lists


namespace OrdinalRay

open Cardinal Set SimpleGraph
open scoped Cardinal

/-- The interaction graph of rayless rows of width at most κ is properly
colorable with κ⁺ colors, however many rows there are. -/
theorem color_interacting_rows {I V : Type} {κ : Cardinal.{0}}
    (infinite : ℵ₀ ≤ κ) (width : #V ≤ κ) (G : SimpleGraph (I ×ₗ V))
    (rayless : ¬ HasRay G) :
    ∃ c : I → (Order.succ κ).ord.ToType, ∀ i j, (rowInteraction G).Adj i j → c i ≠ c j := by
  obtain ⟨T,small,cover⟩ := row_interaction_small_lists infinite width G rayless
  apply coloring_of_bounded_edge_lists infinite _ (rowInteraction G) T small cover
  simpa only [Cardinal.mk_toType,Cardinal.card_ord] using Order.lt_succ κ

/-- Any selected family whose cardinal cofinality exceeds κ⁺ contains a
full-cardinality subfamily with no edges between distinct rows. -/
theorem noninteracting_rows_of_large_cofinality {I V : Type} {κ : Cardinal.{0}}
    (infinite : ℵ₀ ≤ κ) (width : #V ≤ κ) (G : SimpleGraph (I ×ₗ V)) (rayless : ¬ HasRay G)
    (J : Set I) (large : Order.succ κ < (#J).ord.cof) :
    ∃ S : Set I, S ⊆ J ∧ #S = #J ∧ (rowInteraction G).IsIndepSet S := by
  obtain ⟨c,proper⟩ := color_interacting_rows infinite width G rayless
  have infJ : ℵ₀ ≤ #J := infinite.trans ((Order.lt_succ κ).le.trans
    (large.le.trans (Ordinal.cof_ord_le _)))
  have narrow : #((Order.succ κ).ord.ToType) < (#J).ord.cof := by simpa using large
  obtain ⟨a,S,sub,full,mono⟩ := Cardinal.infinite_pigeonhole_set
    (fun i : J => c i.val) (#J) le_rfl infJ narrow
  refine ⟨S,sub,le_antisymm (Cardinal.mk_le_mk_of_subset sub) full,?_⟩
  intro i hi j hj _ edge
  exact proper i j edge ((mono hi).trans (mono hj).symm)

end OrdinalRay

#print axioms OrdinalRay.color_interacting_rows
#print axioms OrdinalRay.noninteracting_rows_of_large_cofinality




namespace OrdinalRay

open Cardinal Set SimpleGraph
open scoped Cardinal

/-- The interaction graph for a family of rows with individually prescribed vertex types. -/
def dependentRowInteraction {I : Type} {V : I → Type} (G : SimpleGraph (Sigma V)) :
    SimpleGraph I where
  Adj i j := i ≠ j ∧ ∃ x : V i, ∃ y : V j, G.Adj ⟨i,x⟩ ⟨j,y⟩
  symm := ⟨fun _ _ ⟨ne,x,y,h⟩ => ⟨ne.symm,y,x,h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Each infinite row can cover edges by listing at most its own cardinality
of other rows, even when widths are unbounded or have small cofinality. -/
theorem dependent_row_small_lists {I : Type} {V : I → Type}
    (infinite : ∀ i, ℵ₀ ≤ #(V i)) (G : SimpleGraph (Sigma V)) (rayless : ¬ HasRay G) :
    ∃ T : I → Set I, (∀ i, #(T i) ≤ #(V i)) ∧
      ∀ i j, (dependentRowInteraction G).Adj i j → j ∈ T i ∨ i ∈ T j := by
  classical
  obtain ⟨F, cover⟩ := finite_edge_lists_of_rayless G rayless
  let part (i : I) (v : V i) : Set I := Sigma.fst '' (F ⟨i,v⟩ : Set (Sigma V))
  let T (i : I) := ⋃ v : V i, part i v
  have small (i : I) : #(T i) ≤ #(V i) := by
    apply mk_iUnion_le_infinite_cardinal (infinite i) le_rfl
    intro v
    exact Cardinal.mk_image_le.trans
      ((Cardinal.lt_aleph0_iff_set_finite.mpr (F ⟨i,v⟩).finite_toSet).le.trans (infinite i))
  refine ⟨T,small,?_⟩
  rintro i j ⟨_,x,y,edge⟩
  rcases cover _ _ edge with h | h
  · exact Or.inl (Set.mem_iUnion.mpr ⟨x,⟨j,y⟩,h,rfl⟩)
  · exact Or.inr (Set.mem_iUnion.mpr ⟨y,⟨i,x⟩,h,rfl⟩)

/-- Every individually bounded cover is realized exactly on these specific
row types. The graph embeds in a disjoint union of stars. -/
theorem dependent_row_graph_iff {I : Type} {V : I → Type}
    (infinite : ∀ i, ℵ₀ ≤ #(V i)) (H : SimpleGraph I) :
    (∃ G : SimpleGraph (Sigma V), ¬ HasRay G ∧ dependentRowInteraction G = H) ↔
    ∃ T : I → Set I, (∀ i, #(T i) ≤ #(V i)) ∧
      ∀ i j, H.Adj i j → j ∈ T i ∨ i ∈ T j := by
  classical
  constructor
  · rintro ⟨G, rayless, rfl⟩
    exact dependent_row_small_lists infinite G rayless
  · rintro ⟨T, small, cover⟩
    let enc (i : I) : T i ↪ V i := Classical.choice ((Cardinal.le_def _ _).mp (small i))
    let owner (i : I) (v : V i) : I := if h : ∃ j : T i, enc i j = v then h.choose.val else i
    have hit (i j : I) (h : j ∈ T i) : ∃ v : V i, owner i v = j := by
      let a : T i := ⟨j,h⟩
      have yes : ∃ b : T i, enc i b = enc i a := ⟨a,rfl⟩
      refine ⟨enc i a,?_⟩
      unfold owner
      split
      next ha => exact congrArg Subtype.val ((enc i).injective ha.choose_spec)
      next no => exact (no yes).elim
    let K := guardedRowStars (fun (_ : I) (a : Sigma V) => owner a.1 a.2) H.Adj
    have rayK : ¬ HasRay K := guardedRowStars_rayless _ _
    have card (i : I) : #(V i) = #(Option (V i)) := by
      rw [Cardinal.mk_option, Cardinal.add_one_eq (infinite i)]
    let d (i : I) : V i ≃ Option (V i) := (Cardinal.eq.mp (card i)).some
    let f (z : Sigma V) : I ×ₗ Option (Sigma V) :=
      toLex (z.1, (d z.1 z.2).map (Sigma.mk z.1))
    have inj : Function.Injective f := by
      rintro ⟨i,x⟩ ⟨j,y⟩ eq
      have ij : i = j := congrArg (fun z : I ×ₗ Option (Sigma V) => (ofLex z).1) eq
      subst j
      have same := congrArg (fun z : I ×ₗ Option (Sigma V) => (ofLex z).2) eq
      apply congrArg (Sigma.mk i)
      apply (d i).injective
      exact Option.map_injective (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2) same
    let G := K.comap f
    have one {i j : I} (h : j ∈ T i) (adj : H.Adj i j) : (dependentRowInteraction G).Adj i j := by
      obtain ⟨v,hv⟩ := hit i j h
      refine ⟨adj.ne,(d i).symm (some v),(d j).symm none,?_⟩
      change K.Adj (toLex (i, ((d i) ((d i).symm (some v))).map (Sigma.mk i)))
        (toLex (j, ((d j) ((d j).symm none)).map (Sigma.mk j)))
      simp only [Equiv.apply_symm_apply, Option.map_none, Option.map_some]
      exact Or.inr ⟨rfl,⟨i,v⟩,rfl,hv,adj.symm⟩
    refine ⟨G,?_,?_⟩
    · rintro ⟨p, distinct, edges⟩
      exact rayK ⟨f ∘ p, inj.comp distinct, edges⟩
    · ext i j
      constructor
      · rintro ⟨_,x,y,edge⟩
        rcases edge with ⟨_,v,_,_,adj⟩ | ⟨_,v,_,_,adj⟩
        · exact adj
        · exact adj.symm
      · intro adj
        exact (cover i j adj).elim (fun h => one h adj) (fun h => (one h adj.symm).symm)

end OrdinalRay

#print axioms OrdinalRay.dependentRowInteraction
#print axioms OrdinalRay.dependent_row_small_lists
#print axioms OrdinalRay.dependent_row_graph_iff




namespace OrdinalRay

open Set SimpleGraph Cardinal Ordinal
open scoped Cardinal

/-- A set with at most κ⁺ elements admits an orientation of every pair
with at most κ names on each outgoing list. -/
theorem pair_lists_of_successor_bound {I : Type} (κ : Cardinal.{0}) (size : #I ≤ Order.succ κ) :
    ∃ L : I → Set I, (∀ i, #(L i) ≤ κ) ∧ ∀ i j, i ≠ j → j ∈ L i ∨ i ∈ L j := by
  classical
  let U := (Order.succ κ).ord.ToType
  have card : #U = Order.succ κ := by simp [U]
  obtain ⟨e⟩ := (Cardinal.le_def I U).mp (size.trans card.ge)
  let L (i : I) : Set I := {j | e j < e i}
  refine ⟨L,?_,?_⟩
  · intro i
    let f : L i ↪ Set.Iio (e i) := ⟨fun j => ⟨e j.val,j.property⟩, fun x y eq =>
      Subtype.ext (e.injective (congrArg (fun q : Set.Iio (e i) => q.val) eq))⟩
    have bound : #(Set.Iio (e i)) < Order.succ κ :=
      (Cardinal.mk_Iio_lt (e i) (by change (#U).ord = typeLT U; simp [U])).trans_eq card
    exact (Cardinal.mk_le_of_injective f.injective).trans (Order.lt_succ_iff.mp bound)
  · intro i j ne
    exact lt_or_gt_of_ne (fun eq : e j = e i => ne (e.injective eq).symm)

/-- Each exact width class below κ contributes at most κ rows, and the
distinct relevant smaller cardinals can be indexed by the initial ordinal of κ. -/
theorem smaller_width_rows_bound {I : Type} (w : I → Cardinal.{0})
    (bound : ∀ μ, #({i | w i = μ} : Set I) ≤ Order.succ μ)
    (κ : Cardinal.{0}) (infinite : ℵ₀ ≤ κ) : #({i | w i < κ} : Set I) ≤ κ := by
  classical
  let U := κ.ord.ToType
  let r (x y : U) := x < y
  let m (x : U) := (Ordinal.typein r x).card
  have whole : Ordinal.type r = κ.ord := Ordinal.type_toType κ.ord
  have below (x : U) : m x < κ :=
    Cardinal.lt_ord.mp ((Ordinal.typein_lt_type r x).trans_eq whole)
  have cover : {i | w i < κ} ⊆ ⋃ x : U, {i : I | w i = m x} := by
    intro i hi
    obtain ⟨x,hx⟩ := Ordinal.typein_surj r ((Cardinal.ord_lt_ord.mpr hi).trans_eq whole.symm)
    refine Set.mem_iUnion.mpr ⟨x,?_⟩
    change w i = (Ordinal.typein r x).card
    rw [hx, Cardinal.card_ord]
  exact (Cardinal.mk_le_mk_of_subset cover).trans (mk_iUnion_le_infinite_cardinal infinite
    (by simp [U]) _ (fun x => (bound (m x)).trans (Order.succ_le_of_lt (below x))))

/-- Individual outgoing budgets cover all pairs precisely when the number
of vertices of each fixed infinite budget μ is at most μ⁺. -/
theorem variable_pair_lists_iff {I : Type} (w : I → Cardinal.{0}) (infinite : ∀ i, ℵ₀ ≤ w i) :
    (∃ L : I → Set I, (∀ i, #(L i) ≤ w i) ∧ ∀ i j, i ≠ j → j ∈ L i ∨ i ∈ L j) ↔
    ∀ μ, #({i | w i = μ} : Set I) ≤ Order.succ μ := by
  classical
  let A (μ : Cardinal.{0}) : Set I := {i | w i = μ}
  constructor
  · rintro ⟨L,small,cover⟩ μ
    change #(A μ) ≤ Order.succ μ
    by_cases used : (A μ).Nonempty
    · obtain ⟨a,ha⟩ := used
      have inf : ℵ₀ ≤ μ := (infinite a).trans_eq ha
      let T (i : A μ) : Set (A μ) := Subtype.val ⁻¹' L i.val
      apply small_pair_lists_cardinal_bound inf T
      · intro i
        let f : T i ↪ L i.val := ⟨fun z => ⟨z.val.val,z.property⟩, fun x y h =>
          Subtype.ext (Subtype.ext (congrArg (fun z : L i.val => z.val) h))⟩
        exact (Cardinal.mk_le_of_injective f.injective).trans ((small i.val).trans_eq i.property)
      · intro i j ne
        exact cover i j (fun eq => ne (Subtype.ext eq))
    · rw [Set.not_nonempty_iff_eq_empty.mp used]
      simp
  · intro bound
    choose Q smallQ coverQ using fun μ => pair_lists_of_successor_bound μ (bound μ)
    let same (i : I) : Set I := Subtype.val '' Q (w i) ⟨i,rfl⟩
    let lower (i : I) : Set I := {j | w j < w i}
    have share {μ : Cardinal.{0}} {i j : I} (hi : w i = μ) (hj : w j = μ)
        (h : (⟨j,hj⟩ : A μ) ∈ Q μ ⟨i,hi⟩) : j ∈ same i := by
      subst μ
      exact ⟨⟨j,hj⟩,h,rfl⟩
    refine ⟨fun i => lower i ∪ same i,?_,?_⟩
    · intro i
      have hs : #(same i) ≤ w i := Cardinal.mk_image_le.trans (smallQ _ _)
      exact (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le (infinite i)
        (smaller_width_rows_bound w bound (w i) (infinite i)) hs)
    · intro i j ne
      rcases lt_trichotomy (w j) (w i) with lt | eq | gt
      · exact Or.inl (Or.inl lt)
      · let a : A (w i) := ⟨i,rfl⟩
        let b : A (w i) := ⟨j,eq⟩
        have sides := coverQ (w i) a b (fun h => ne (congrArg Subtype.val h))
        exact sides.elim (fun h => Or.inl (Or.inr (share rfl eq h)))
          (fun h => Or.inr (Or.inr (share eq rfl h)))
      · exact Or.inr (Or.inl gt)

/-- All graphs can be realized as crossings of rayless rows of prescribed
infinite sizes iff every width class has size at most its cardinal successor. -/
theorem all_dependent_row_graphs_iff {I : Type} {V : I → Type} (infinite : ∀ i, ℵ₀ ≤ #(V i)) :
    (∀ H : SimpleGraph I, ∃ G : SimpleGraph (Sigma V), ¬ HasRay G ∧ dependentRowInteraction G = H) ↔
    ∀ μ, #({i : I | #(V i) = μ} : Set I) ≤ Order.succ μ := by
  constructor
  · intro all
    obtain ⟨L,small,cover⟩ := (dependent_row_graph_iff infinite ⊤).mp (all ⊤)
    exact (variable_pair_lists_iff (fun i => #(V i)) infinite).mp ⟨L,small,cover⟩
  · intro bound H
    obtain ⟨L,small,cover⟩ := (variable_pair_lists_iff (fun i => #(V i)) infinite).mpr bound
    exact (dependent_row_graph_iff infinite H).mpr ⟨L,small,fun i j adj => cover i j adj.ne⟩

end OrdinalRay

#print axioms OrdinalRay.pair_lists_of_successor_bound
#print axioms OrdinalRay.smaller_width_rows_bound
#print axioms OrdinalRay.variable_pair_lists_iff
#print axioms OrdinalRay.all_dependent_row_graphs_iff


namespace OrdinalRay

open Set SimpleGraph Cardinal
open scoped Cardinal

/-- Extending a graph by isolated vertices preserves raylessness. -/
theorem rayless_map_embedding {X Y : Type} (e : X ↪ Y) (G : SimpleGraph X)
    (rayless : ¬ HasRay G) : ¬ HasRay (G.map e) := by
  classical
  rintro ⟨p, inj, step⟩
  have lift (n : ℕ) : ∃ x, e x = p n := by
    obtain ⟨x, _, _, hx, _⟩ := (SimpleGraph.map_adj e G _ _).mp (step n)
    exact ⟨x, hx⟩
  choose q hq using lift
  refine rayless ⟨q, fun i j eq => inj ((hq i).symm.trans ((congrArg e eq).trans (hq j))), ?_⟩
  intro n
  obtain ⟨x, y, edge, hx, hy⟩ := (SimpleGraph.map_adj e G _ _).mp (step n)
  rwa [← e.injective (hx.trans (hq n).symm), ← e.injective (hy.trans (hq (n + 1)).symm)]


end OrdinalRay

namespace OrdinalRay

open Set Cardinal SimpleGraph
open scoped Cardinal

/-- Vertices carry levels. Within a level every edge meets a row centered
at that level, and only the requested crossing edges are introduced. -/
def rowLevelGraph {I L : Type} (center : I → L) (slots : I → Set L) (H : SimpleGraph I) :
    SimpleGraph (Σ i, slots i) where
  Adj z w := z.2.val = w.2.val ∧
    (center z.1 = z.2.val ∨ center w.1 = w.2.val) ∧ H.Adj z.1 w.1
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

/-- Finitely many centers at each level preclude rays, even when the set of
levels and every individual row are arbitrarily large. -/
theorem row_level_graph_rayless {I L : Type} (center : I → L) (slots : I → Set L)
    (few : ∀ l, {i | center i = l}.Finite) (H : SimpleGraph I) :
    ¬ HasRay (rowLevelGraph center slots H) := by
  classical
  rintro ⟨p, inj, step⟩
  let l := (p 0).2.val
  have level (n : ℕ) : (p n).2.val = l := by
    induction n with
    | zero => rfl
    | succ n ih => exact (step n).1.symm.trans ih
  have pick (n : ℕ) : ∃ d : Fin 2, center (p (2*n+d.val)).1 = l := by
    rcases (step (2*n)).2.1 with h | h
    · exact ⟨0,by simpa using h.trans (level (2*n))⟩
    · exact ⟨1,h.trans (level (2*n+1))⟩
  choose d good using pick
  let t (n : ℕ) := 2*n+(d n).val
  let c (n : ℕ) : {i | center i = l} := ⟨(p (t n)).1,good n⟩
  have unique {z w : Σ i, slots i} (ij : z.1 = w.1) (eq : z.2.val = w.2.val) : z = w := by
    rcases z with ⟨i,x⟩
    rcases w with ⟨j,y⟩
    change i = j at ij
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext eq)
  have distinct : Function.Injective c := by
    intro n m h
    have eq := inj (unique (congrArg Subtype.val h) ((level (t n)).trans (level (t m)).symm))
    have nlt := (d n).isLt
    have mlt := (d m).isLt
    dsimp only [t] at eq
    omega
  have large : ℵ₀ ≤ #({i | center i = l} : Set I) := by
    simpa using Cardinal.mk_le_of_injective distinct
  exact (Cardinal.lt_aleph0_iff_set_finite.mpr (few l)).not_ge large

/-- A sparse family of centers and enough slots for the opposite endpoint of
each required edge realize a crossing graph on exactly the prescribed rows. -/
theorem realize_by_row_levels {I L : Type} {V : I → Type} (H : SimpleGraph I)
    (center : I → L) (slots : I → Set L) (own : ∀ i, center i ∈ slots i)
    (few : ∀ l, {i | center i = l}.Finite) (size : ∀ i, #(slots i) ≤ #(V i))
    (cover : ∀ i j, H.Adj i j → center j ∈ slots i ∨ center i ∈ slots j) :
    ∃ G : SimpleGraph (Sigma V), ¬ HasRay G ∧ dependentRowInteraction G = H := by
  classical
  let e (i : I) : slots i ↪ V i := Classical.choice ((Cardinal.le_def _ _).mp (size i))
  let f : (Σ i, slots i) ↪ Sigma V := ⟨fun z => ⟨z.1,e z.1 z.2⟩,by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have ij : i = j := congrArg Sigma.fst eq
    subst j
    exact congrArg (Sigma.mk i) ((e i).injective (eq_of_heq (Sigma.mk.inj eq).2))⟩
  let K := rowLevelGraph center slots H
  let G := K.map f
  have one {i j : I} (edge : H.Adj i j) (hit : center j ∈ slots i) :
      (dependentRowInteraction G).Adj i j := by
    let x : slots i := ⟨center j,hit⟩
    let y : slots j := ⟨center j,own j⟩
    refine ⟨edge.ne,e i x,e j y,(SimpleGraph.map_adj f K _ _).mpr ?_⟩
    exact ⟨⟨i,x⟩,⟨j,y⟩,⟨rfl,Or.inr rfl,edge⟩,rfl,rfl⟩
  refine ⟨G,rayless_map_embedding f K (row_level_graph_rayless center slots few H),?_⟩
  ext i j
  constructor
  · rintro ⟨_,x,y,edge⟩
    obtain ⟨z,w,adj,hz,hw⟩ := (SimpleGraph.map_adj f K _ _).mp edge
    have iz : z.1 = i := congrArg Sigma.fst hz
    have jw : w.1 = j := congrArg Sigma.fst hw
    exact iz ▸ jw ▸ adj.2.2
  · intro edge
    exact (cover i j edge).elim (one edge) (fun h => (one edge.symm h).symm)

end OrdinalRay

#print axioms OrdinalRay.rowLevelGraph
#print axioms OrdinalRay.row_level_graph_rayless
#print axioms OrdinalRay.realize_by_row_levels

namespace OrdinalRay

open SimpleGraph

/-- A chain of finite simple path segments on mutually disjoint vertex
sets can be concatenated to a ray. Every segment includes its endpoints;
a segment containing just one vertex is allowed. -/
theorem hasRay_of_path_segments {V : Type} (G : SimpleGraph V)
    (last : ℕ → ℕ) (point : ℕ → ℕ → V)
    (unique : ∀ i j a b, a ≤ last i → b ≤ last j →
      point i a = point j b → i = j ∧ a = b)
    (inside : ∀ n k, k < last n → G.Adj (point n k) (point n (k+1)))
    (cross : ∀ n, G.Adj (point n (last n)) (point (n+1) 0)) : HasRay G := by
  let step (p : ℕ × ℕ) := if p.2 < last p.1 then (p.1,p.2+1) else (p.1+1,0)
  let loc : ℕ → ℕ × ℕ := Nat.rec (0,0) (fun _ p => step p)
  have next (n : ℕ) : loc (n+1) = step (loc n) := rfl
  have bound (n : ℕ) : (loc n).2 ≤ last (loc n).1 := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n _ =>
      rw [next]
      unfold step
      split
      · exact Nat.succ_le_of_lt ‹_›
      · exact Nat.zero_le _
  have increasing : StrictMono (fun n => toLex (loc n)) := by
    apply strictMono_nat_of_lt_succ
    intro n
    change Prod.Lex (· < ·) (· < ·) (loc n) (loc (n+1))
    rw [next]
    generalize loc n = p
    obtain ⟨a,b⟩ := p
    dsimp [step]
    split
    · exact Prod.Lex.right _ (Nat.lt_succ_self _)
    · exact Prod.Lex.left _ _ (Nat.lt_succ_self _)
  refine ⟨fun n => point (loc n).1 (loc n).2,?_,?_⟩
  · intro i j eq
    obtain ⟨h,k⟩ := unique _ _ _ _ (bound i) (bound j) eq
    exact increasing.injective (congrArg toLex (Prod.ext h k))
  · intro n
    change G.Adj (point (loc n).1 (loc n).2) (point (loc (n+1)).1 (loc (n+1)).2)
    rw [next]
    generalize h : loc n = p
    obtain ⟨a,b⟩ := p
    have hb : b ≤ last a := by simpa [h] using bound n
    dsimp [step]
    split
    · exact inside a b ‹_›
    · have : b = last a := by omega
      simpa only [this] using cross a

end OrdinalRay

namespace OrdinalRay

open SimpleGraph

/-- Lifting a ray of distinct rows only requires a within-row connection
between its incoming and outgoing endpoints. The connecting finite paths
may have unbounded lengths. -/
theorem hasRay_of_linked_rows {I V : Type} (G : SimpleGraph (I ×ₗ V))
    (row : ℕ → I) (inj : Function.Injective row) (enter leave : ℕ → V)
    (connected : ∀ n, (G.comap (fun x : V => toLex (row n,x))).Reachable (enter n) (leave n))
    (cross : ∀ n, G.Adj (toLex (row n,leave n)) (toLex (row (n+1),enter (n+1)))) :
    HasRay G := by
  classical
  let P (n : ℕ) := (connected n).some.toPath
  let w (n : ℕ) : (G.comap (fun x : V => toLex (row n,x))).Walk (enter n) (leave n) := (P n).val
  apply hasRay_of_path_segments G (fun n => (w n).length)
    (fun n k => toLex (row n,(w n).getVert k))
  · intro i j a b ha hb eq
    have ij : i = j := inj (congrArg (fun v : I ×ₗ V => (ofLex v).1) eq)
    subst j
    exact ⟨rfl,(P i).property.getVert_injOn ha hb
      (congrArg (fun v : I ×ₗ V => (ofLex v).2) eq)⟩
  · intro n k hk
    exact (w n).adj_getVert_succ hk
  · intro n
    simpa only [Walk.getVert_length,Walk.getVert_zero] using cross n

end OrdinalRay

namespace OrdinalRay

universe u

/-- One cell of a finite colouring of an infinite subset of the natural numbers is infinite. -/
theorem infinite_colour_cell {C : Type u} [Finite C] (S : Set ℕ) (large : S.Infinite)
    (colour : ℕ → C) : ∃ c : C, {n : ℕ | n ∈ S ∧ colour n = c}.Infinite := by
  classical
  by_contra h
  have small (c : C) : {n : ℕ | n ∈ S ∧ colour n = c}.Finite := by
    by_contra hc
    exact h ⟨c, hc⟩
  apply large
  apply (Set.finite_iUnion small).subset
  intro n hn
  exact Set.mem_iUnion.mpr ⟨colour n, hn, rfl⟩

/-- Infinite Ramsey for pairs with an arbitrary finite palette. The entries of each pair
are read in subsequence order, so no symmetry assumption on the array is needed. -/
theorem homogeneous_pairs {C : Type u} [Finite C] (colour : ℕ → ℕ → C) :
    ∃ (f : ℕ → ℕ) (c : C), Function.Injective f ∧
      ∀ i j, i < j → colour (f i) (f j) = c := by
  classical
  let Reservoir := {S : Set ℕ // S.Infinite}
  let point (S : Reservoir) := S.property.nonempty.choose
  have mem (S : Reservoir) : point S ∈ S.val := S.property.nonempty.choose_spec
  let tail (S : Reservoir) := S.val \ {point S}
  have large (S : Reservoir) : (tail S).Infinite :=
    S.property.sdiff (Set.finite_singleton _)
  let key (S : Reservoir) := (infinite_colour_cell (tail S) (large S) (colour (point S))).choose
  let next (S : Reservoir) : Reservoir :=
    ⟨{n | n ∈ tail S ∧ colour (point S) n = key S},
      (infinite_colour_cell (tail S) (large S) (colour (point S))).choose_spec⟩
  let seq : ℕ → Reservoir := Nat.rec ⟨Set.univ, Set.infinite_univ⟩ (fun _ S => next S)
  have nested : Antitone (fun i => (seq i).val) := by
    apply antitone_nat_of_succ_le
    intro i n hn
    change n ∈ (next (seq i)).val at hn
    exact hn.1.1
  have later (i j : ℕ) (ij : i < j) : point (seq j) ∈ (next (seq i)).val :=
    nested (Nat.succ_le_of_lt ij) (mem (seq j))
  have apart (i j : ℕ) (ij : i < j) : point (seq i) ≠ point (seq j) := by
    intro eq
    exact (later i j ij).1.2 (Set.mem_singleton_iff.mpr eq.symm)
  obtain ⟨c, hc⟩ := infinite_colour_cell Set.univ Set.infinite_univ (fun i => key (seq i))
  let inds := Nat.nth (fun i => i ∈ (Set.univ : Set ℕ) ∧ key (seq i) = c)
  have inc : StrictMono inds := Nat.nth_strictMono hc
  have same (i : ℕ) : key (seq (inds i)) = c := (Nat.nth_mem_of_infinite hc i).2
  refine ⟨fun i => point (seq (inds i)), c, ?_, ?_⟩
  · intro i j eq
    rcases lt_trichotomy i j with h | h | h
    · exact (apart _ _ (inc h) eq).elim
    · exact h
    · exact (apart _ _ (inc h) eq.symm).elim
  · intro i j h
    exact (later _ _ (inc h)).2.trans (same i)

end OrdinalRay

namespace OrdinalRay

open SimpleGraph Set

/-- An endpoint of an edge to a different row. -/
def RowEndpoint {I V : Type} (G : SimpleGraph (I ×ₗ V)) (i : I) (x : V) : Prop :=
  ∃ j : I, j ≠ i ∧ ∃ y : V, G.Adj (toLex (i,x)) (toLex (j,y))

/-- The external endpoints of the row are covered by at most k+1 connected
components. Labels on other vertices have no bearing on the condition. -/
def PortClasses {I V : Type} (G : SimpleGraph (I ×ₗ V)) (i : I) (k : ℕ) : Prop :=
  ∃ color : V → Fin (k+1), ∀ x y, RowEndpoint G i x → RowEndpoint G i y →
    color x = color y → (G.comap (fun z : V => toLex (i,z))).Reachable x y

/-- A clique of interacting rows with a uniform finite bound on the number
of components needed for the external endpoints forces an actual ray.
Color the two ends of each crossing and pass to a homogeneous subsequence.
Alternate low and high indices so both endpoints used within an intermediate
row have the same color, even if the two colors on a crossing are different. -/
theorem hasRay_of_finitely_many_port_classes {I V : Type} (G : SimpleGraph (I ×ₗ V))
    (r : ℕ → I) (inj : Function.Injective r)
    (clique : ∀ i j, i < j → (rowInteraction G).Adj (r i) (r j))
    (k : ℕ) (classes : ∀ n, PortClasses G (r n) k) : HasRay G := by
  classical
  choose color connect using classes
  have edge (i j : ℕ) (ne : i ≠ j) :
      ∃ x y : V, G.Adj (toLex (r i,x)) (toLex (r j,y)) := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact (clique i j h).2
    · exact ((clique j i h).symm).2
  let defaultPoint := (edge 0 1 (by decide)).choose
  have choosePair (i j : ℕ) : ∃ x y : V, i ≠ j → G.Adj (toLex (r i,x)) (toLex (r j,y)) := by
    by_cases ne : i ≠ j
    · obtain ⟨x,y,h⟩ := edge i j ne
      exact ⟨x,y,fun _ => h⟩
    · exact ⟨defaultPoint,defaultPoint,fun h => (ne h).elim⟩
  choose first last crossed using choosePair
  obtain ⟨f,c,distinct,mono⟩ := homogeneous_pairs
    (fun i j => (color i (first i j),color j (last i j)))
  let row (a : ℕ) := r (f a)
  let port (a b : ℕ) := if a < b then first (f a) (f b) else last (f b) (f a)
  have increasing_edge (a b : ℕ) (h : a < b) :
      G.Adj (toLex (row a,port a b)) (toLex (row b,port b a)) := by
    simpa [row,port,h,not_lt.mpr h.le] using crossed (f a) (f b) (distinct.ne h.ne)
  have linked (a b : ℕ) (ne : a ≠ b) : G.Adj (toLex (row a,port a b)) (toLex (row b,port b a)) := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact increasing_edge a b h
    · exact (increasing_edge b a h).symm
  have external (a b : ℕ) (ne : a ≠ b) : RowEndpoint G (row a) (port a b) :=
    ⟨row b,(inj.comp distinct).ne ne.symm,port b a,linked a b ne⟩
  have tag (a b : ℕ) (ne : a ≠ b) : color (f a) (port a b) = if a < b then c.1 else c.2 := by
    rcases lt_or_gt_of_ne ne with h | h
    · simpa [port,h] using congrArg Prod.fst (mono a b h)
    · simpa [port,not_lt.mpr h.le] using congrArg Prod.snd (mono b a h)
  let z (n : ℕ) := if n % 2 = 0 then n else n+2
  have zi : Function.Injective z := by
    intro a b h
    dsimp only [z] at h
    split_ifs at h <;> omega
  have sameSide (n : ℕ) : z (n+1) < z n ↔ z (n+1) < z (n+2) := by
    dsimp only [z]
    split_ifs <;> omega
  let enter (n : ℕ) : V := Nat.casesOn n (port (z 0) (z 1)) (fun t => port (z (t+1)) (z t))
  let leave (n : ℕ) := port (z n) (z (n+1))
  apply hasRay_of_linked_rows G (fun n => row (z n)) ((inj.comp distinct).comp zi) enter leave
  · intro n
    cases n with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ n =>
      have back : z (n+1) ≠ z n := zi.ne (by omega)
      have front : z (n+1) ≠ z (n+2) := zi.ne (by omega)
      apply connect (f (z (n+1))) _ _ (external _ _ back) (external _ _ front)
      rw [tag _ _ back,tag _ _ front]
      by_cases lt : z (n+1) < z n
      · simp [lt,(sameSide n).mp lt]
      · have other : ¬ z (n+1) < z (n+2) := fun h => lt ((sameSide n).mpr h)
        simp [lt,other]
  · intro n
    exact linked _ _ (zi.ne (by omega))

end OrdinalRay

namespace OrdinalRay

open Set Cardinal SimpleGraph
open scoped Cardinal

/-- For finite nonempty rows, one vertex at level k suffices in every row of
size at least k+1. At level k all edges meet a row of size exactly k+1. -/
def finiteWidthGraph {I : Type} (a : I → ℕ) (H : SimpleGraph I) :
    SimpleGraph (Σ i, Fin (a i + 1)) where
  Adj z w := z.2.val = w.2.val ∧ (a z.1 = z.2.val ∨ a w.1 = w.2.val) ∧ H.Adj z.1 w.1
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

theorem finite_width_graph_realizes {I : Type} (a : I → ℕ) (H : SimpleGraph I) :
    dependentRowInteraction (finiteWidthGraph a H) = H := by
  ext i j
  constructor
  · rintro ⟨_,x,y,h⟩
    exact h.2.2
  · intro h
    let k := min (a i) (a j)
    let x : Fin (a i + 1) := ⟨k,Nat.lt_succ_of_le (min_le_left _ _)⟩
    let y : Fin (a j + 1) := ⟨k,Nat.lt_succ_of_le (min_le_right _ _)⟩
    refine ⟨h.ne,x,y,rfl,?_,h⟩
    rcases le_total (a i) (a j) with le | le
    · exact Or.inl (min_eq_left le).symm
    · exact Or.inr (min_eq_right le).symm

theorem finite_width_graph_rayless {I : Type} (a : I → ℕ) (few : ∀ k, {i | a i = k}.Finite)
    (H : SimpleGraph I) : ¬ HasRay (finiteWidthGraph a H) := by
  classical
  rintro ⟨p, inj, step⟩
  let k := (p 0).2.val
  have level (n : ℕ) : (p n).2.val = k := by
    induction n with
    | zero => rfl
    | succ n ih => exact (step n).1.symm.trans ih
  have pick (n : ℕ) : ∃ d : Fin 2, a (p (2*n+d.val)).1 = k := by
    rcases (step (2*n)).2.1 with h | h
    · exact ⟨0,by simpa using h.trans (level (2*n))⟩
    · exact ⟨1,h.trans (level (2*n+1))⟩
  choose d good using pick
  let t (n : ℕ) := 2*n+(d n).val
  let c (n : ℕ) : {i | a i = k} := ⟨(p (t n)).1,good n⟩
  let center (i : I) : Σ j, Fin (a j + 1) := ⟨i,Fin.last (a i)⟩
  have center_eq (z : Σ j, Fin (a j + 1)) (h : z.2.val = a z.1) : z = center z.1 := by
    rcases z with ⟨i,v⟩
    exact congrArg (Sigma.mk i) (Fin.ext h)
  have id (n : ℕ) : p (t n) = center (c n).val :=
    center_eq _ ((level (t n)).trans (good n).symm)
  have distinct : Function.Injective c := by
    intro n m h
    have eq := inj ((id n).trans ((congrArg (fun z : {i | a i = k} => center z.val) h).trans (id m).symm))
    have nlt := (d n).isLt
    have mlt := (d m).isLt
    dsimp only [t] at eq
    omega
  have large : ℵ₀ ≤ #({i | a i = k} : Set I) := by
    simpa using Cardinal.mk_le_of_injective distinct
  exact (Cardinal.lt_aleph0_iff_set_finite.mpr (few k)).not_ge large

/-- A clique of uniformly finite rows in a rayless graph has finitely many rows. -/
theorem finite_width_clique_class {I : Type} (a : I → ℕ) (G : SimpleGraph (Σ i, Fin (a i + 1)))
    (rayless : ¬ HasRay G) (complete : dependentRowInteraction G = ⊤) (k : ℕ) :
    {i | a i = k}.Finite := by
  classical
  by_contra bad
  let B := {i : I | a i = k}
  have : Infinite B := Set.infinite_coe_iff.mpr bad
  let r := Infinite.natEmbedding B
  let e (n : ℕ) : Fin (k+1) ≃ Fin (a (r n).val + 1) := finCongr (by rw [(r n).property])
  let f (z : ℕ ×ₗ Fin (k+1)) : Σ i, Fin (a i + 1) :=
    ⟨(r (ofLex z).1).val,e (ofLex z).1 (ofLex z).2⟩
  have inj : Function.Injective f := by
    rintro ⟨n,x⟩ ⟨m,y⟩ eq
    have nm : n = m := r.injective (Subtype.ext (congrArg Sigma.fst eq))
    subst m
    have xy : x = y := (e n).injective (eq_of_heq (Sigma.mk.inj eq).2)
    cases xy
    rfl
  let K := G.comap f
  have clique (n m : ℕ) (lt : n < m) : (rowInteraction K).Adj n m := by
    have ne : (r n).val ≠ (r m).val := fun h => lt.ne (r.injective (Subtype.ext h))
    have hit : (dependentRowInteraction G).Adj (r n).val (r m).val := by rw [complete]; exact ne
    obtain ⟨x,y,edge⟩ := hit.2
    refine ⟨lt.ne,(e n).symm x,(e m).symm y,?_⟩
    change G.Adj ⟨(r n).val,(e n) ((e n).symm x)⟩ ⟨(r m).val,(e m) ((e m).symm y)⟩
    simpa only [Equiv.apply_symm_apply] using edge
  have classes (n : ℕ) : PortClasses K n k := by
    refine ⟨id,?_⟩
    intro x y _ _ h
    exact (show x = y from h) ▸ SimpleGraph.Reachable.refl _
  obtain ⟨p, distinct, edges⟩ := hasRay_of_finitely_many_port_classes K id Function.injective_id clique k classes
  exact rayless ⟨f ∘ p,inj.comp distinct,edges⟩

/-- All graphs are realizable with these finite, nonempty prescribed rows
exactly when every individual finite row size occurs only finitely often. -/
theorem all_finite_row_graphs_iff {I : Type} (a : I → ℕ) :
    (∀ H : SimpleGraph I, ∃ G : SimpleGraph (Σ i, Fin (a i + 1)),
      ¬ HasRay G ∧ dependentRowInteraction G = H) ↔ ∀ k, {i | a i = k}.Finite := by
  constructor
  · intro all
    obtain ⟨G,rayless,complete⟩ := all ⊤
    exact finite_width_clique_class a G rayless complete
  · intro few H
    exact ⟨finiteWidthGraph a H,finite_width_graph_rayless a few H,finite_width_graph_realizes a H⟩

end OrdinalRay

namespace OrdinalRay

open Set Cardinal SimpleGraph
open scoped Cardinal

/-- Assign natural-number levels to the finite rows and a different private
level to each infinite row. An infinite row has room for every finite level
in addition to its list of other infinite rows. -/
theorem mixed_row_graph_suffices {I : Type} {V : I → Type} (f : I → Option ℕ)
    (finiteSize : ∀ i k, f i = some k → (k+1 : ℕ) ≤ #(V i))
    (few : ∀ k, {i | f i = some k}.Finite)
    (infinite : ∀ i, f i = none → ℵ₀ ≤ #(V i))
    (bound : ∀ μ, #({j : {i | f i = none} | #(V j.val) = μ} : Set _) ≤ Order.succ μ)
    (H : SimpleGraph I) :
    ∃ G : SimpleGraph (Sigma V), ¬ HasRay G ∧ dependentRowInteraction G = H := by
  classical
  let J := {i | f i = none}
  let w (j : J) := #(V j.val)
  obtain ⟨T,small,all⟩ := (variable_pair_lists_iff w (fun j => infinite j.val j.property)).mpr bound
  let c (i : I) : ℕ ⊕ J := if h : f i = none then Sum.inr ⟨i,h⟩ else Sum.inl ((f i).getD 0)
  let top (j : J) : Set J := {j} ∪ T j
  let s (i : I) : Set (ℕ ⊕ J) := if h : f i = none then
    Set.range Sum.inl ∪ Sum.inr '' top ⟨i,h⟩ else
    Set.range (fun x : Fin ((f i).getD 0 + 1) => Sum.inl x.val)
  have natural (i : I) (k : ℕ) (hi : f i = some k) : c i = Sum.inl k := by simp [c,hi]
  have large (i : I) (hi : f i = none) : c i = Sum.inr (⟨i,hi⟩ : J) := by simp [c,hi]
  have hasFin {i : I} {k t : ℕ} (hi : f i = some k) (ht : t ≤ k) :
      Sum.inl t ∈ s i := by
    simp only [s,hi,reduceCtorEq,↓reduceDIte]
    have hk : (f i).getD 0 = k := by simp [hi]
    exact ⟨⟨t,Nat.lt_succ_of_le (ht.trans_eq hk.symm)⟩,rfl⟩
  have hasNat {i : I} (hi : f i = none) (k : ℕ) : Sum.inl k ∈ s i := by
    simp only [s,hi,↓reduceDIte]
    exact Or.inl ⟨k,rfl⟩
  have hasLarge {i : I} (hi : f i = none) (j : J) (hj : j ∈ top ⟨i,hi⟩) :
      Sum.inr j ∈ s i := by
    simp only [s,hi,↓reduceDIte]
    exact Or.inr ⟨j,hj,rfl⟩
  apply realize_by_row_levels H c s
  · intro i
    cases hi : f i with
    | some k => rw [natural i k hi]; exact hasFin hi le_rfl
    | none => rw [large i hi]; exact hasLarge hi _ (Or.inl rfl)
  · intro l
    cases l with
    | inl k =>
      apply (few k).subset
      intro i h
      change c i = Sum.inl k at h
      cases hi : f i with
      | none => rw [large i hi] at h; contradiction
      | some t =>
        rw [natural i t hi] at h
        exact hi.trans (congrArg some (Sum.inl.inj h))
    | inr j =>
      apply (Set.finite_singleton j.val).subset
      intro i h
      change c i = Sum.inr j at h
      cases hi : f i with
      | some t => rw [natural i t hi] at h; contradiction
      | none => rw [large i hi] at h; exact congrArg Subtype.val (Sum.inr.inj h)
  · intro i
    cases hi : f i with
    | some k =>
      simp only [s,hi,reduceCtorEq,↓reduceDIte]
      apply Cardinal.mk_range_le.trans
      simpa [hi] using finiteSize i k hi
    | none =>
      let j : J := ⟨i,hi⟩
      have inf := infinite i hi
      have single : #({j} : Set J) ≤ #(V i) := by simp; exact Cardinal.one_le_aleph0.trans inf
      have card : #(top j) ≤ #(V i) := (Cardinal.mk_union_le _ _).trans
        (Cardinal.add_le_of_le inf single (small j))
      have nat : #(Set.range (Sum.inl : ℕ → ℕ ⊕ J)) ≤ #(V i) :=
        Cardinal.mk_range_le.trans (by simpa using inf)
      simp only [s,hi,↓reduceDIte]
      exact (Cardinal.mk_union_le _ _).trans
        (Cardinal.add_le_of_le inf nat (Cardinal.mk_image_le.trans card))
  · intro i j edge
    cases hi : f i with
    | some k =>
      cases hj : f j with
      | some n =>
        rw [natural i k hi,natural j n hj]
        exact (le_total n k).elim (fun h => Or.inl (hasFin hi h)) (fun h => Or.inr (hasFin hj h))
      | none => exact Or.inr ((natural i k hi) ▸ hasNat hj k)
    | none =>
      cases hj : f j with
      | some n => exact Or.inl ((natural j n hj) ▸ hasNat hi n)
      | none =>
        let a : J := ⟨i,hi⟩
        let b : J := ⟨j,hj⟩
        rw [large i hi,large j hj]
        exact (all a b (fun h => edge.ne (congrArg Subtype.val h))).elim
          (fun h => Or.inl (hasLarge hi b (Or.inr h))) (fun h => Or.inr (hasLarge hj a (Or.inr h)))

end OrdinalRay

#print axioms OrdinalRay.mixed_row_graph_suffices

namespace OrdinalRay

open Set SimpleGraph Cardinal
open scoped Cardinal

/-- Restriction to chosen rows, with any rowwise change of coordinates,
preserves a complete crossing graph and the absence of rays. -/
theorem complete_row_restriction {I J : Type} {V : I → Type} {W : J → Type}
    (e : J ↪ I) (d : ∀ j, W j ≃ V (e j)) (G : SimpleGraph (Sigma V))
    (rayless : ¬ HasRay G) (complete : dependentRowInteraction G = ⊤) :
    ∃ K : SimpleGraph (Sigma W), ¬ HasRay K ∧ dependentRowInteraction K = ⊤ := by
  let f (z : Sigma W) : Sigma V := ⟨e z.1,d z.1 z.2⟩
  have inj : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have ij : i = j := e.injective (congrArg Sigma.fst eq)
    subst j
    exact congrArg (Sigma.mk i) ((d i).injective (eq_of_heq (Sigma.mk.inj eq).2))
  refine ⟨G.comap f,?_,?_⟩
  · rintro ⟨p,distinct,edge⟩
    exact rayless ⟨f ∘ p,inj.comp distinct,edge⟩
  · ext i j
    constructor
    · exact fun h => h.1
    · intro ne
      have hit : (dependentRowInteraction G).Adj (e i) (e j) := by
        rw [complete]; exact fun eq => ne (e.injective eq)
      obtain ⟨x,y,edge⟩ := hit.2
      refine ⟨ne,(d i).symm x,(d j).symm y,?_⟩
      change G.Adj ⟨e i,d i ((d i).symm x)⟩ ⟨e j,d j ((d j).symm y)⟩
      simpa only [Equiv.apply_symm_apply] using edge

/-- Complete realizability forces finite multiplicity at every positive finite
width and successor-cardinal multiplicity at each infinite width. -/
theorem complete_row_width_bounds {I : Type} {V : I → Type} (G : SimpleGraph (Sigma V))
    (rayless : ¬ HasRay G) (complete : dependentRowInteraction G = ⊤) :
    (∀ k : ℕ, {i | #(V i) = ((k+1 : ℕ) : Cardinal)}.Finite) ∧
    ∀ μ, ℵ₀ ≤ μ → #({i | #(V i) = μ} : Set I) ≤ Order.succ μ := by
  classical
  constructor
  · intro k
    let J := {i | #(V i) = ((k+1 : ℕ) : Cardinal)}
    let e : J ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
    let d (j : J) : Fin (k+1) ≃ V (e j) := (Cardinal.eq.mp (by simpa [e] using j.property.symm)).some
    obtain ⟨K,ray,cross⟩ := complete_row_restriction e d G rayless complete
    have finite := finite_width_clique_class (fun _ : J => k) K ray cross k
    have all : (Set.univ : Set J).Finite := by simpa using finite
    exact Cardinal.lt_aleph0_iff_set_finite.mp (Cardinal.lt_aleph0_iff_finite.mpr
      (Set.finite_univ_iff.mp all))
  · intro μ inf
    let J := {i | #(V i) = μ}
    let e : J ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
    obtain ⟨K,ray,cross⟩ := complete_row_restriction e (fun j => Equiv.refl (V (e j))) G rayless complete
    obtain ⟨T,small,hit⟩ := dependent_row_small_lists (fun j : J => inf.trans_eq j.property.symm) K ray
    apply small_pair_lists_cardinal_bound inf T (fun j => (small j).trans_eq j.property)
    intro i j ne
    exact hit i j (by rw [cross]; exact ne)

/-- For arbitrary vertex types, every graph is realized exactly under the
width-class bounds, with empty rows possible only on subsingleton index sets. -/
theorem all_row_graphs_iff {I : Type} (V : I → Type) :
    (∀ H : SimpleGraph I, ∃ G : SimpleGraph (Sigma V), ¬ HasRay G ∧ dependentRowInteraction G = H) ↔
    (Subsingleton I ∨ ∀ i, Nonempty (V i)) ∧
    (∀ k : ℕ, {i | #(V i) = ((k+1 : ℕ) : Cardinal)}.Finite) ∧
    ∀ μ, ℵ₀ ≤ μ → #({i | #(V i) = μ} : Set I) ≤ Order.succ μ := by
  classical
  constructor
  · intro all
    obtain ⟨G,ray,complete⟩ := all ⊤
    refine ⟨?_,complete_row_width_bounds G ray complete⟩
    rcases subsingleton_or_nontrivial I with trivial | nt
    · exact Or.inl trivial
    · right
      intro i
      obtain ⟨j,ne⟩ := exists_ne i
      have hit : (dependentRowInteraction G).Adj i j := by rw [complete]; exact ne.symm
      exact ⟨hit.2.choose⟩
  · rintro ⟨(trivial | pos),few,bound⟩ H
    · let _ : Subsingleton I := trivial
      refine ⟨⊥,?_,?_⟩
      · rintro ⟨p,_,edge⟩
        exact edge 0
      · ext i j
        exact ⟨fun x => (x.1 (Subsingleton.elim i j)).elim,
          fun x => (x.ne (Subsingleton.elim i j)).elim⟩
    · let E (i : I) := ∃ k : ℕ, #(V i) = ((k+1 : ℕ) : Cardinal)
      let f (i : I) : Option ℕ := if h : E i then some h.choose else none
      have marker (i : I) (k : ℕ) (hi : f i = some k) : #(V i) = ((k+1 : ℕ) : Cardinal) := by
        unfold f at hi
        split at hi
        next hex => exact (Option.some.inj hi) ▸ hex.choose_spec
        next => contradiction
      have large (i : I) (hi : f i = none) : ℵ₀ ≤ #(V i) := by
        by_contra! small
        let _ : Finite (V i) := Cardinal.lt_aleph0_iff_finite.mp small
        let _ : Fintype (V i) := Fintype.ofFinite _
        let _ : Nonempty (V i) := pos i
        have hp : 0 < Fintype.card (V i) := Fintype.card_pos
        obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
        have existsK : E i := ⟨k,by rw [Cardinal.mk_fintype,hk]⟩
        simp [f,existsK] at hi
      apply mixed_row_graph_suffices f (fun i k hi => (marker i k hi).ge)
        (fun k => (few k).subset (fun i h => marker i k h)) large _ H
      intro μ
      let A := {j : {i | f i = none} | #(V j.val) = μ}
      by_cases yes : A.Nonempty
      · obtain ⟨j,good⟩ := yes
        let g : A ↪ {i | #(V i) = μ} := ⟨fun x => ⟨x.val.val,x.property⟩,
          fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : {i | #(V i) = μ} => z.val) h))⟩
        exact (Cardinal.mk_le_of_injective g.injective).trans (bound μ ((large j.val j.property).trans_eq good))
      · change #A ≤ Order.succ μ
        rw [Set.not_nonempty_iff_eq_empty.mp yes]
        simp

end OrdinalRay

#print axioms OrdinalRay.complete_row_restriction
#print axioms OrdinalRay.complete_row_width_bounds
#print axioms OrdinalRay.all_row_graphs_iff

#eval Lean.versionString
