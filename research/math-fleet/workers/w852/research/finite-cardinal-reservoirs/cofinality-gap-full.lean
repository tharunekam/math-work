import Mathlib
section SourceRaylessColorComponents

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

end SourceRaylessColorComponents

section SourceRay

namespace OrdinalRay

universe u

def HasRay {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ f : ℕ → V, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))

end OrdinalRay

end SourceRay

section SourceRaylessComponentInduction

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

end SourceRaylessComponentInduction

section SourceRaylessInductionCriterion

namespace OrdinalRay

open SimpleGraph Set

/-- A ray living entirely in the specified ambient vertex set. -/
def HasRayIn {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ f : ℕ → V, Function.Injective f ∧ (∀ n, f n ∈ S) ∧ ∀ n, G.Adj (f n) (f (n+1))

/-- A ray stays in one component of its carrier. -/
theorem raylessOn_closedUnderComponents {V : Type} (G : SimpleGraph V) :
    ClosedUnderComponents G (fun S => ¬ HasRayIn G S) := by
  intro S all
  rintro ⟨f,inj,inside,edges⟩
  let H := G.induce S
  let x (n : ℕ) : S := ⟨f n,inside n⟩
  let k := H.connectedComponentMk (x 0)
  have belongs (n : ℕ) : x n ∈ k.supp := by
    induction n with
    | zero => rfl
    | succ n ih =>
      exact (k.mem_supp_congr_adj (show H.Adj (x n) (x (n+1)) from edges n)).mp ih
  exact all k ⟨f,inj,fun n => ⟨x n,belongs n,rfl⟩,edges⟩

/-- Deleting a single vertex from a ray leaves an infinite tail. -/
theorem raylessOn_restore_vertex {V : Type} (G : SimpleGraph V) (S : Set V) (v : V)
    (good : ¬ HasRayIn G (S \ {v})) : ¬ HasRayIn G S := by
  classical
  rintro ⟨f,inj,inside,edges⟩
  have after : ∃ k : ℕ, ∀ n : ℕ, f (k+n) ≠ v := by
    by_cases some : ∃ i, f i = v
    · obtain ⟨i,hi⟩ := some
      refine ⟨i+1,?_⟩
      intro n eq
      have contradiction := inj (eq.trans hi.symm)
      omega
    · exact ⟨0,fun n eq => some ⟨0+n,eq⟩⟩
  obtain ⟨k,avoids⟩ := after
  exact good ⟨fun n => f (k+n), fun _ _ eq => Nat.add_left_cancel (inj eq),
    fun n => ⟨inside _,avoids n⟩, fun n => edges (k+n)⟩

/-- Raylessness is exactly validity of structural induction by component
unions and single-vertex restorations. The criterion ranges over all
properties of vertex sets, with no countability hypothesis. -/
theorem rayless_iff_component_induction {V : Type} (G : SimpleGraph V) :
    ¬ HasRay G ↔ ∀ P : Set V → Prop, ClosedUnderComponents G P →
      (∀ (S : Set V) (v : V), P (S \ {v}) → P S) → ∀ S : Set V, P S := by
  constructor
  · exact fun no P comp add => rayless_component_induction G no P comp add
  · intro scheme
    have no := scheme (fun S => ¬ HasRayIn G S) (raylessOn_closedUnderComponents G)
      (raylessOn_restore_vertex G) Set.univ
    rintro ⟨f,inj,edges⟩
    exact no ⟨f,inj,fun _ => trivial,edges⟩

end OrdinalRay

end SourceRaylessInductionCriterion

section SourceDominatingVertexRestore

namespace OrdinalRay

open Set SimpleGraph

/-- Every nonempty connected induced vertex set has a vertex adjacent
to every other vertex in that set. -/
def DominatedRegionsOn {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ A : Set V, A ⊆ S → A.Nonempty → ConnectedCutsOn G A →
    ∃ r ∈ A, ∀ x ∈ A, x ≠ r → G.Adj r x

/-- A rayless supergraph on S with a dominating vertex in each
nonempty connected region. Outside S its edges have no significance. -/
def DominatingCompletionOn {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ H : SimpleGraph V, (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → H.Adj x y) ∧
    (¬ HasRayIn H S) ∧ DominatedRegionsOn H S

/-- If no internal edge leaves B, a connected subset meeting B lies entirely in B. -/
theorem connected_region_subset_of_closed {V : Type} (G : SimpleGraph V) {A B : Set V}
    (cuts : ConnectedCutsOn G A) (meet : (A ∩ B).Nonempty)
    (closed : ∀ x ∈ A ∩ B, ∀ y ∈ A, G.Adj x y → y ∈ B) : A ⊆ B := by
  intro y hy
  by_contra out
  have outside : (A \ (A ∩ B)).Nonempty := ⟨y,hy,fun h => out h.2⟩
  obtain ⟨u,hu,v,hv,edge⟩ := cuts (A ∩ B) Set.inter_subset_left meet outside
  exact hv.2 ⟨hv.1,closed u hu v hv.1 edge⟩

/-- Adjoining a universal vertex preserves the completion property. -/
theorem dominatingCompletion_restore {V : Type} (G : SimpleGraph V) (S : Set V) (r : V)
    (old : DominatingCompletionOn G (S \ {r})) : DominatingCompletionOn G S := by
  classical
  obtain ⟨K,containsEdge,no,dominates⟩ := old
  let H : SimpleGraph V := {
    Adj := fun x y => K.Adj x y ∨ (x = r ∧ y ≠ r) ∨ (y = r ∧ x ≠ r)
    symm := ⟨fun _ _ h => h.elim (fun e => Or.inl e.symm)
      (fun p => p.elim (fun k => Or.inr (Or.inr k)) (fun k => Or.inr (Or.inl k)))⟩
    loopless := ⟨fun x h => h.elim (fun e => K.loopless.irrefl x e)
      (fun p => p.elim (fun k => k.2 k.1) (fun k => k.2 k.1))⟩ }
  have restrict {x y : V} (hx : x ≠ r) (hy : y ≠ r) (e : H.Adj x y) : K.Adj x y :=
    e.elim id (fun p => p.elim (fun k => (hx k.1).elim) (fun k => (hy k.1).elim))
  refine ⟨H,?_,?_,?_⟩
  · intro x hx y hy e
    by_cases a : x = r
    · exact Or.inr (Or.inl ⟨a,fun b => e.ne (a.trans b.symm)⟩)
    · by_cases b : y = r
      · exact Or.inr (Or.inr ⟨b,a⟩)
      · exact Or.inl (containsEdge x ⟨hx,a⟩ y ⟨hy,b⟩ e)
  · apply raylessOn_restore_vertex H S r
    rintro ⟨f,inj,inside,edges⟩
    exact no ⟨f,inj,inside,fun n => restrict (inside n).2 (inside (n+1)).2 (edges n)⟩
  · intro A sub ne cuts
    by_cases root : r ∈ A
    · exact ⟨r,root,fun _ _ diff => Or.inr (Or.inl ⟨rfl,diff⟩)⟩
    · have diff {x : V} (hx : x ∈ A) : x ≠ r := fun eq => root (eq ▸ hx)
      have cutsK : ConnectedCutsOn K A := by
        intro B incl both rest
        obtain ⟨u,hu,v,hv,e⟩ := cuts B incl both rest
        exact ⟨u,hu,v,hv,restrict (diff (incl hu)) (diff hv.1) e⟩
      obtain ⟨x,hx,dom⟩ := dominates A (fun _ h => ⟨sub h,diff h⟩) ne cutsK
      exact ⟨x,hx,fun y hy e => Or.inl (dom y hy e)⟩

end OrdinalRay

end SourceDominatingVertexRestore

section SourceDominatingGraphCompletion

namespace OrdinalRay

open Set SimpleGraph

/-- The component sets in ambient coordinates are pairwise disjoint. -/
theorem induced_components_eq_of_common {V : Type} (G : SimpleGraph V) (S : Set V)
    {k l : (G.induce S).ConnectedComponent} {x : V} (hx : x ∈ inducedComponentSet G S k)
    (hy : x ∈ inducedComponentSet G S l) : k = l := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,eq⟩ := hy
  have same : v = u := Subtype.ext eq
  subst v
  exact SimpleGraph.ConnectedComponent.eq_of_common_vertex hu hv

/-- Assemble independent supergraphs of the components without introducing
new paths or connected regions across different parts. -/
theorem dominatingCompletion_components {V : Type} (G : SimpleGraph V) :
    ClosedUnderComponents G (DominatingCompletionOn G) := by
  classical
  intro S all
  let P := inducedComponentSet G S
  have each (k : (G.induce S).ConnectedComponent) : ∃ K : SimpleGraph V,
      (∀ x ∈ P k, ∀ y ∈ P k, G.Adj x y → K.Adj x y) ∧ ¬ HasRayIn K (P k) ∧
      DominatedRegionsOn K (P k) := all k
  choose K contain no dom using each
  let H : SimpleGraph V := {
    Adj := fun x y => ∃ k, x ∈ P k ∧ y ∈ P k ∧ (K k).Adj x y
    symm := ⟨fun _ _ ⟨k,hx,hy,e⟩ => ⟨k,hy,hx,e.symm⟩⟩
    loopless := ⟨by rintro x ⟨k,_,_,e⟩; exact e.ne rfl⟩ }
  have localEdge {k} {x y : V} (hx : x ∈ P k) (e : H.Adj x y) : y ∈ P k ∧ (K k).Adj x y := by
    obtain ⟨l,hl,hy,ed⟩ := e
    have same : l = k := induced_components_eq_of_common G S hl hx
    subst l
    exact ⟨hy,ed⟩
  have part {x : V} (hx : x ∈ S) : x ∈ P ((G.induce S).connectedComponentMk ⟨x,hx⟩) :=
    ⟨⟨x,hx⟩,rfl,rfl⟩
  refine ⟨H,?_,?_,?_⟩
  · intro x hx y hy e
    let k := (G.induce S).connectedComponentMk ⟨x,hx⟩
    have ax : x ∈ P k := part hx
    have by' : y ∈ P k := (inducedComponentSet_properties G S k).2.2.2 x ax y hy e
    exact ⟨k,ax,by',contain k x ax y by' e⟩
  · rintro ⟨f,inj,inside,edges⟩
    let k := (G.induce S).connectedComponentMk ⟨f 0,inside 0⟩
    have same (n : ℕ) : f n ∈ P k := by
      induction n with
      | zero => exact part (inside 0)
      | succ n ih => exact (localEdge ih (edges n)).1
    exact no k ⟨f,inj,same,fun n => (localEdge (same n) (edges n)).2⟩
  · intro A sub ne cuts
    obtain ⟨x,hx⟩ := ne
    let k := (G.induce S).connectedComponentMk ⟨x,sub hx⟩
    have ax : x ∈ P k := part (sub hx)
    have incl : A ⊆ P k := connected_region_subset_of_closed H cuts ⟨x,hx,ax⟩
      (fun _ hu _ _ e => (localEdge hu.2 e).1)
    have inK : ConnectedCutsOn (K k) A := by
      intro B inc both rest
      obtain ⟨u,hu,v,hv,e⟩ := cuts B inc both rest
      exact ⟨u,hu,v,hv,(localEdge (incl (inc hu)) e).2⟩
    obtain ⟨r,hr,root⟩ := dom k A incl ⟨x,hx⟩ inK
    exact ⟨r,hr,fun y hy diff => ⟨k,incl hr,incl hy,root y hy diff⟩⟩

/-- Every rayless simple graph has a rayless supergraph on exactly the
same vertices in which every nonempty connected induced subgraph has
a dominating vertex. -/
theorem rayless_dominating_completion {V : Type} (G : SimpleGraph V) (rayless : ¬ HasRay G) :
    ∃ H : SimpleGraph V, G ≤ H ∧ ¬ HasRay H ∧ DominatedRegionsOn H Set.univ := by
  obtain ⟨H,inc,no,dom⟩ := rayless_component_induction G rayless (DominatingCompletionOn G)
    (dominatingCompletion_components G) (dominatingCompletion_restore G) Set.univ
  refine ⟨H,fun x y e => inc x trivial y trivial e,?_,dom⟩
  rintro ⟨f,inj,e⟩
  exact no ⟨f,inj,fun _ => trivial,e⟩

end OrdinalRay

end SourceDominatingGraphCompletion

section SourceDominatingRayCliques

namespace OrdinalRay

open SimpleGraph Set

/-- A countably infinite clique with its vertices explicitly enumerated. -/
def HasInfiniteClique {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ f : ℕ → V, Function.Injective f ∧ ∀ i j, i < j → G.Adj (f i) (f j)

/-- The range of any tail of an edge-following sequence is connected. -/
theorem connected_tail_of_walk {V : Type} (G : SimpleGraph V) (f : ℕ → V)
    (edges : ∀ n, G.Adj (f n) (f (n+1))) (k : ℕ) :
    ConnectedCutsOn G (Set.range (fun n : ℕ => f (k+n))) := by
  classical
  intro B sub ne rest
  by_contra no
  have atTail (n : ℕ) : f (k+n) ∈ Set.range (fun i : ℕ => f (k+i)) := ⟨n,rfl⟩
  have adjacent (n : ℕ) : G.Adj (f (k+n)) (f (k+(n+1))) := edges (k+n)
  have step (n : ℕ) : f (k+n) ∈ B ↔ f (k+(n+1)) ∈ B := by
    constructor
    · intro inside
      by_contra outside
      exact no ⟨_,inside,_,⟨atTail (n+1),outside⟩,adjacent n⟩
    · intro inside
      by_contra outside
      exact no ⟨_,inside,_,⟨atTail n,outside⟩,(adjacent n).symm⟩
  have same (n : ℕ) : f (k+n) ∈ B ↔ f (k+0) ∈ B := by
    induction n with
    | zero => rfl
    | succ n ih => exact (step n).symm.trans ih
  obtain ⟨x,hx⟩ := ne
  obtain ⟨i,rfl⟩ := sub hx
  obtain ⟨y,⟨j,rfl⟩,outside⟩ := rest
  exact outside ((same j).mpr ((same i).mp hx))

/-- In a graph with a dominating vertex in every nonempty connected
region, every ray contains a subsequence that spans an infinite clique. -/
theorem ray_subsequence_infinite_clique {V : Type} (G : SimpleGraph V) (dom : DominatedRegionsOn G Set.univ)
    (f : ℕ → V) (inj : Function.Injective f) (edges : ∀ n, G.Adj (f n) (f (n+1))) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ i j, i < j → G.Adj (f (g i)) (f (g j)) := by
  classical
  have root (k : ℕ) : ∃ i : ℕ, k ≤ i ∧ ∀ j : ℕ, k ≤ j → i < j → G.Adj (f i) (f j) := by
    let T := Set.range (fun n : ℕ => f (k+n))
    obtain ⟨x,⟨n,rfl⟩,all⟩ := dom T (Set.subset_univ _) ⟨f (k+0),0,rfl⟩
      (connected_tail_of_walk G f edges k)
    refine ⟨k+n,Nat.le_add_right _ _,?_⟩
    intro j large lt
    apply all
    · exact ⟨j-k,congrArg f (by omega)⟩
    · exact fun eq => lt.ne' (inj eq)
  choose a ahead joins using root
  let T : ℕ → ℕ := Nat.rec 0 (fun _ k => a k+1)
  have next (n : ℕ) : T (n+1) = a (T n) + 1 := rfl
  have inc : StrictMono T := strictMono_nat_of_lt_succ (fun n => (ahead (T n)).trans_lt (Nat.lt_succ_self _))
  let g (n : ℕ) := a (T n)
  have strict : StrictMono g := by
    intro i j lt
    have bound : T (i+1) ≤ T j := inc.monotone lt
    exact (Nat.lt_succ_self (g i)).trans_le (bound.trans (ahead (T j)))
  exact ⟨g,strict,fun i j lt => joins (T i) (g j) ((ahead _).trans (strict lt).le) (strict lt)⟩

theorem ray_iff_infinite_clique_of_dominated {V : Type} (G : SimpleGraph V)
    (dom : DominatedRegionsOn G Set.univ) : HasRay G ↔ HasInfiniteClique G := by
  constructor
  · rintro ⟨f,inj,edges⟩
    obtain ⟨g,strict,all⟩ := ray_subsequence_infinite_clique G dom f inj edges
    exact ⟨fun n => f (g n),inj.comp strict.injective,all⟩
  · rintro ⟨f,inj,all⟩
    exact ⟨f,inj,fun n => all n (n+1) (Nat.lt_succ_self n)⟩

end OrdinalRay

end SourceDominatingRayCliques

section SourceNestedGraphNeighborhoods

namespace OrdinalRay

open SimpleGraph Set

/-- The closed neighborhood in ambient vertex coordinates. -/
def closedGraphNeighbors {V : Type} (G : SimpleGraph V) (x : V) : Set V :=
  {y | y = x ∨ G.Adj x y}

theorem closedGraphNeighbors_symmetric {V : Type} (G : SimpleGraph V) {x y : V}
    (h : y ∈ closedGraphNeighbors G x) : x ∈ closedGraphNeighbors G y :=
  h.elim (fun eq => Or.inl eq.symm) (fun e => Or.inr e.symm)

/-- In a graph with hereditary connected domination, adjacent vertices
have comparable closed neighborhoods. Four vertices suffice to witness
any violation. -/
theorem closed_neighbors_nested_on_edges {V : Type} (G : SimpleGraph V)
    (dom : DominatedRegionsOn G Set.univ) {x y : V} (edge : G.Adj x y) :
    closedGraphNeighbors G x ⊆ closedGraphNeighbors G y ∨
    closedGraphNeighbors G y ⊆ closedGraphNeighbors G x := by
  classical
  by_contra neither
  obtain ⟨a,ax,ay⟩ := Set.not_subset.mp (fun h => neither (Or.inl h))
  obtain ⟨b,by',bx⟩ := Set.not_subset.mp (fun h => neither (Or.inr h))
  have xa : G.Adj x a := ax.elim (fun eq => (ay (eq ▸ Or.inr edge.symm)).elim) id
  have yb : G.Adj y b := by'.elim (fun eq => (bx (eq ▸ Or.inr edge)).elim) id
  let A : Set V := {a,x,y,b}
  have xA : x ∈ A := by simp [A]
  let k := (G.induce A).connectedComponentMk ⟨x,xA⟩
  let C := inducedComponentSet G A k
  obtain ⟨sub,nonempty,cuts,closed⟩ := inducedComponentSet_properties G A k
  have xc : x ∈ C := ⟨⟨x,xA⟩,rfl,rfl⟩
  have yc := closed x xc y (by simp [A]) edge
  have ac := closed x xc a (by simp [A]) xa
  have bc := closed y yc b (by simp [A]) yb
  obtain ⟨r,hr,root⟩ := dom C (Set.subset_univ _) nonempty cuts
  have member {z : V} (hz : z ∈ C) : z ∈ closedGraphNeighbors G r := by
    by_cases eq : z = r
    · exact Or.inl eq
    · exact Or.inr (root z hz eq)
  have cases : r = a ∨ r = x ∨ r = y ∨ r = b := by simpa only [A,Set.mem_insert_iff,Set.mem_singleton_iff] using sub hr
  rcases cases with eq | eq | eq | eq
  · subst r
    exact ay (closedGraphNeighbors_symmetric G (member yc))
  · subst r
    exact bx (member bc)
  · subst r
    exact ay (member ac)
  · subst r
    exact bx (closedGraphNeighbors_symmetric G (member xc))

/-- All vertices with a closed neighborhood containing that of x form a
clique. On a rayless graph this upper cone must therefore be finite. -/
theorem finite_neighborhood_upper_cone {V : Type} (G : SimpleGraph V) (rayless : ¬ HasRay G) (x : V) :
    ({y : V | closedGraphNeighbors G x ⊆ closedGraphNeighbors G y} : Set V).Finite := by
  classical
  let C := {y : V | closedGraphNeighbors G x ⊆ closedGraphNeighbors G y}
  by_contra big
  have : Infinite C := Set.infinite_coe_iff.mpr big
  let e := Infinite.natEmbedding C
  let g (n : ℕ) : V := (e n).val
  have inj : Function.Injective g := Subtype.val_injective.comp e.injective
  apply rayless
  refine ⟨g,inj,fun n => ?_⟩
  have mem : x ∈ closedGraphNeighbors G (g (n+1)) := (e (n+1)).property (Or.inl rfl)
  have joined : g (n+1) ∈ closedGraphNeighbors G (g n) :=
    (e n).property (closedGraphNeighbors_symmetric G mem)
  exact joined.elim (fun eq => (Nat.succ_ne_self n (inj eq)).elim) id

end OrdinalRay

end SourceNestedGraphNeighborhoods

section SourceInfiniteCodegreeClosure

namespace OrdinalRay

open Set SimpleGraph

/-- Distinct vertices with infinitely many common neighbors are adjacent. -/
def InfiniteCodegreeClosed {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ x y : V, x ≠ y → (G.neighborSet x ∩ G.neighborSet y).Infinite → G.Adj x y

/-- A rayless completion with nested neighborhoods is closed under infinite codegrees. -/
theorem infiniteCodegreeClosed_of_dominated {V : Type} (H : SimpleGraph V)
    (rayless : ¬ HasRay H) (dom : DominatedRegionsOn H Set.univ) : InfiniteCodegreeClosed H := by
  intro x y distinct large
  by_contra no
  apply large
  apply (finite_neighborhood_upper_cone H rayless x).subset
  intro z hz
  rcases closed_neighbors_nested_on_edges H dom hz.1 with up | down
  · exact up
  · have h : y ∈ closedGraphNeighbors H x := down (Or.inr hz.2.symm)
    exact (h.elim (fun eq => distinct eq.symm) no).elim

/-- The least supergraph closed under infinite common-neighbor edges. -/
def infiniteCodegreeClosure {V : Type} (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∀ H : SimpleGraph V, G ≤ H → InfiniteCodegreeClosed H → H.Adj x y
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun H incl closed => (h.2 H incl closed).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem le_infiniteCodegreeClosure {V : Type} (G : SimpleGraph V) : G ≤ infiniteCodegreeClosure G :=
  fun _ _ h => ⟨h.ne,fun _ incl _ => incl h⟩

theorem infiniteCodegreeClosure_le {V : Type} {G H : SimpleGraph V}
    (incl : G ≤ H) (closed : InfiniteCodegreeClosed H) : infiniteCodegreeClosure G ≤ H :=
  fun _ _ h => h.2 H incl closed

theorem infiniteCodegreeClosure_closed {V : Type} (G : SimpleGraph V) :
    InfiniteCodegreeClosed (infiniteCodegreeClosure G) := by
  intro x y distinct large
  refine ⟨distinct,?_⟩
  intro H sub closed
  have incl : infiniteCodegreeClosure G ≤ H := infiniteCodegreeClosure_le sub closed
  apply closed x y distinct
  intro small
  apply large
  exact small.subset (fun z (h : z ∈ (infiniteCodegreeClosure G).neighborSet x ∩
    (infiniteCodegreeClosure G).neighborSet y) => ⟨incl h.1,incl h.2⟩)

theorem infiniteCodegreeClosure_mono {V : Type} {G H : SimpleGraph V} (incl : G ≤ H) :
    infiniteCodegreeClosure G ≤ infiniteCodegreeClosure H :=
  infiniteCodegreeClosure_le (incl.trans (le_infiniteCodegreeClosure H)) (infiniteCodegreeClosure_closed H)

theorem infiniteCodegreeClosure_idempotent {V : Type} (G : SimpleGraph V) :
    infiniteCodegreeClosure (infiniteCodegreeClosure G) = infiniteCodegreeClosure G :=
  le_antisymm (infiniteCodegreeClosure_le le_rfl (infiniteCodegreeClosure_closed G))
    (le_infiniteCodegreeClosure _)

/-- Closing under infinite common-neighbor edges preserves the existence of a ray, in both directions. -/
theorem hasRay_infiniteCodegreeClosure_iff {V : Type} (G : SimpleGraph V) :
    HasRay (infiniteCodegreeClosure G) ↔ HasRay G := by
  constructor
  · intro path
    by_contra rayless
    obtain ⟨H,sub,no,dom⟩ := rayless_dominating_completion G rayless
    have incl := infiniteCodegreeClosure_le sub (infiniteCodegreeClosed_of_dominated H no dom)
    obtain ⟨f,inj,edges⟩ := path
    exact no ⟨f,inj,fun n => incl (edges n)⟩
  · rintro ⟨f,inj,edges⟩
    exact ⟨f,inj,fun n => le_infiniteCodegreeClosure G (edges n)⟩

/-- For a rayless graph, only finitely many vertices can have a large neighborhood
for any notion of largeness in which two large sets meet in infinitely many points. -/
theorem finite_large_neighborhoods {V : Type} (G : SimpleGraph V) (rayless : ¬ HasRay G)
    (Large : Set V → Prop) (pairwise : ∀ A B, Large A → Large B → (A ∩ B).Infinite) :
    {x : V | Large (G.neighborSet x)}.Finite := by
  classical
  let B := {x : V | Large (G.neighborSet x)}
  by_contra big
  have : Infinite B := Set.infinite_coe_iff.mpr big
  let e := Infinite.natEmbedding B
  let f (n : ℕ) : V := (e n).val
  have inj : Function.Injective f := Subtype.val_injective.comp e.injective
  apply rayless
  apply (hasRay_infiniteCodegreeClosure_iff G).mp
  refine ⟨f,inj,fun n => ?_⟩
  apply infiniteCodegreeClosure_closed G _ _ (fun eq => Nat.ne_of_lt (Nat.lt_succ_self n) (inj eq))
  have large : (G.neighborSet (f n) ∩ G.neighborSet (f (n+1))).Infinite :=
    pairwise _ _ (e n).property (e (n+1)).property
  intro small
  apply large
  exact small.subset (fun z (h : z ∈ G.neighborSet (f n) ∩ G.neighborSet (f (n+1))) =>
    ⟨le_infiniteCodegreeClosure G h.1,le_infiniteCodegreeClosure G h.2⟩)

end OrdinalRay

end SourceInfiniteCodegreeClosure

section SourceHomogeneousPairs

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

end SourceHomogeneousPairs

section SourceJointIndependentTuples

namespace OrdinalRay

open SimpleGraph Set

/-- The ordered half-graph pattern with no diagonal edges forces a ray. The two shores may overlap. -/
theorem hasRay_of_ordered_half_graph {V : Type} (G : SimpleGraph V) (a b : ℕ → V)
    (diag : ∀ i, ¬ G.Adj (a i) (b i)) (edges : ∀ i j, i < j → G.Adj (a i) (b j)) :
    HasRay G := by
  have adiff (i j : ℕ) (h : i < j) : a i ≠ a j := by
    intro eq
    exact diag j (eq ▸ edges i j h)
  have bdiff (i j : ℕ) (h : i < j) : b i ≠ b j := by
    intro eq
    exact diag i (eq.symm ▸ edges i j h)
  have ai : Function.Injective a := by
    intro i j eq
    rcases lt_trichotomy i j with h|h|h
    · exact (adiff i j h eq).elim
    · exact h
    · exact (adiff j i h eq.symm).elim
  have bi : Function.Injective b := by
    intro i j eq
    rcases lt_trichotomy i j with h|h|h
    · exact (bdiff i j h eq).elim
    · exact h
    · exact (bdiff j i h eq.symm).elim
  apply (hasRay_infiniteCodegreeClosure_iff G).mp
  refine ⟨a,ai,fun i => ?_⟩
  apply infiniteCodegreeClosure_closed G _ _ (adiff _ _ (Nat.lt_succ_self _))
  let tail (n : ℕ) := b (i+2+n)
  have injective : Function.Injective tail := fun _ _ eq => Nat.add_left_cancel (bi eq)
  intro small
  apply Set.infinite_range_of_injective injective
  apply small.subset
  rintro _ ⟨n,rfl⟩
  exact ⟨le_infiniteCodegreeClosure G (edges i (i+2+n) (by omega)),
    le_infiniteCodegreeClosure G (edges (i+1) (i+2+n) (by omega))⟩

/-- In any sequence of independent tuples of one fixed finite shape, infinitely
many tuples together form an independent set. Repetitions within tuples are allowed. -/
theorem infinite_jointly_independent_tuples {V I : Type} [Finite I] (G : SimpleGraph V)
    (rayless : ¬ HasRay G) (p : ℕ → I → V) (indep : ∀ i a b, ¬ G.Adj (p i a) (p i b)) :
    ∃ f : ℕ → ℕ, Function.Injective f ∧ ∀ i j a b, ¬ G.Adj (p (f i) a) (p (f j) b) := by
  classical
  let color (i j : ℕ) (a b : I) : Bool := decide (G.Adj (p i a) (p j b))
  obtain ⟨f,c,injective,same⟩ := homogeneous_pairs color
  have clear (a b : I) : c a b = false := by
    by_contra bad
    have all (i j : ℕ) (ij : i < j) : G.Adj (p (f i) a) (p (f j) b) := by
      have h := congrFun (congrFun (same i j ij) a) b
      have t : c a b = true := by cases h' : c a b <;> simp_all
      exact of_decide_eq_true (h.trans t)
    exact rayless (hasRay_of_ordered_half_graph G (fun i => p (f i) a) (fun i => p (f i) b)
      (fun i => indep _ a b) all)
  have forward (i j : ℕ) (ij : i < j) (a b : I) : ¬ G.Adj (p (f i) a) (p (f j) b) := by
    have h := congrFun (congrFun (same i j ij) a) b
    exact of_decide_eq_false (h.trans (clear a b))
  refine ⟨f,injective,?_⟩
  intro i j a b
  rcases lt_trichotomy i j with h|rfl|h
  · exact forward _ _ h a b
  · exact indep _ a b
  · exact fun e => forward _ _ h b a e.symm

/-- A pairwise incompatible family of independent tuples of fixed finite shape is finite. -/
theorem finite_incompatible_independent_tuples {V I J : Type} [Finite I] (G : SimpleGraph V)
    (rayless : ¬ HasRay G) (p : J → I → V) (indep : ∀ i a b, ¬ G.Adj (p i a) (p i b))
    (conflict : ∀ i j, i ≠ j → ∃ a b, G.Adj (p i a) (p j b)) : Finite J := by
  classical
  by_contra nonfinite
  have : Infinite J := not_finite_iff_infinite.mp nonfinite
  let e := Infinite.natEmbedding J
  obtain ⟨f,inj,no⟩ := infinite_jointly_independent_tuples G rayless
    (fun i => p (e i)) (fun i => indep (e i))
  obtain ⟨a,b,h⟩ := conflict (e (f 0)) (e (f 1)) (fun eq => Nat.zero_ne_one (inj (e.injective eq)))
  exact no 0 1 a b h

end OrdinalRay

end SourceJointIndependentTuples

section SourceIndependentConditionAntichains

namespace OrdinalRay

open Set SimpleGraph

/-- In any pairwise incompatible family of finite independent conditions of a fixed
cardinality, there are only finitely many conditions. -/
theorem finite_incompatible_conditions_of_card_eq {V J : Type} (G : SimpleGraph V)
    (rayless : ¬ HasRay G) (p : J → Finset V) (indep : ∀ i, G.IsIndepSet (p i : Set V))
    (conflict : ∀ i j, i ≠ j → ∃ x ∈ p i, ∃ y ∈ p j, G.Adj x y)
    (n : ℕ) (size : ∀ i, (p i).card = n) : Finite J := by
  classical
  let enum (i : J) : (p i : Type) ≃ Fin n := Fintype.equivFinOfCardEq (by simpa using size i)
  let q (i : J) (a : Fin n) : V := ((enum i).symm a).val
  apply finite_incompatible_independent_tuples G rayless q
  · intro i a b edge
    exact (isIndepSet_iff G).mp (indep i) ((enum i).symm a).property
      ((enum i).symm b).property edge.ne edge
  · intro i j ij
    obtain ⟨x,hx,y,hy,edge⟩ := conflict i j ij
    refine ⟨enum i ⟨x,hx⟩,enum j ⟨y,hy⟩,?_⟩
    simpa [q] using edge

/-- The partial order of finite independent sets ordered by extension is
sigma-finite-cc. Every antichain is countable, and its fixed-size layers are finite. -/
theorem countable_incompatible_independent_conditions {V J : Type} (G : SimpleGraph V)
    (rayless : ¬ HasRay G) (p : J → Finset V) (indep : ∀ i, G.IsIndepSet (p i : Set V))
    (conflict : ∀ i j, i ≠ j → ∃ x ∈ p i, ∃ y ∈ p j, G.Adj x y) : Countable J := by
  classical
  let C (n : ℕ) := {i : J // (p i).card = n}
  have (n : ℕ) : Finite (C n) := finite_incompatible_conditions_of_card_eq G rayless
    (fun i : C n => p i.val) (fun i => indep i.val)
    (fun i j ne => conflict i.val j.val (fun eq => ne (Subtype.ext eq))) n (fun i => i.property)
  let code (i : J) : Σ n, C n := ⟨(p i).card,⟨i,rfl⟩⟩
  have injective : Function.Injective code := by
    intro i j eq
    exact congrArg (fun z : Σ n, C n => z.2.val) eq
  exact injective.countable

end OrdinalRay

end SourceIndependentConditionAntichains

section SourceIndependentConditionForcing

namespace OrdinalRay

open SimpleGraph Set

/-- Finite independent sets from the permitted vertices, ordered by inclusion.
An upper bound is a common stronger condition. -/
def IndependentCondition {V : Type} (G : SimpleGraph V) (W : Set V) :=
  {p : Finset V // (p : Set V) ⊆ W ∧ G.IsIndepSet (p : Set V)}

instance {V : Type} (G : SimpleGraph V) (W : Set V) : PartialOrder (IndependentCondition G W) :=
  inferInstanceAs (PartialOrder {p : Finset V // (p : Set V) ⊆ W ∧ G.IsIndepSet (p : Set V)})

instance {V : Type} (G : SimpleGraph V) (W : Set V) : Nonempty (IndependentCondition G W) :=
  ⟨⟨∅,by simp,by simp⟩⟩

/-- Two finite independent conditions have a common extension exactly when no edge
joins a vertex of the first to a vertex of the second. -/
theorem independent_conditions_compatible_iff {V : Type} (G : SimpleGraph V) (W : Set V)
    (p q : IndependentCondition G W) :
    (∃ r : IndependentCondition G W, p ≤ r ∧ q ≤ r) ↔
      ∀ x ∈ p.val, ∀ y ∈ q.val, ¬ G.Adj x y := by
  classical
  constructor
  · rintro ⟨r,pr,qr⟩ x hx y hy edge
    exact (isIndepSet_iff G).mp r.property.2 (pr hx) (qr hy) edge.ne edge
  · intro no
    have sub : ((p.val ∪ q.val : Finset V) : Set V) ⊆ W := by
      intro x hx
      exact (Finset.mem_union.mp hx).elim (p.property.1 ·) (q.property.1 ·)
    have good : G.IsIndepSet ((p.val ∪ q.val : Finset V) : Set V) := by
      apply (isIndepSet_iff G).mpr
      intro x hx y hy ne
      rcases Finset.mem_union.mp hx with px|qx <;> rcases Finset.mem_union.mp hy with py|qy
      · exact (isIndepSet_iff G).mp p.property.2 px py ne
      · exact no x px y qy
      · exact fun edge => no y py x qx edge.symm
      · exact (isIndepSet_iff G).mp q.property.2 qx qy ne
    exact ⟨⟨_,sub,good⟩,Finset.subset_union_left,Finset.subset_union_right⟩

/-- Countable chain condition in the common-extension formulation. -/
def CommonExtensionCCC (P : Type) [Preorder P] : Prop :=
  ∀ A : Set P, (∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ ∃ r : P, p ≤ r ∧ q ≤ r) → A.Countable

theorem independent_condition_ccc {V : Type} (G : SimpleGraph V) (rayless : ¬ HasRay G)
    (W : Set V) : CommonExtensionCCC (IndependentCondition G W) := by
  classical
  intro A anti
  apply Set.countable_coe_iff.mp
  apply countable_incompatible_independent_conditions G rayless (fun i : A => i.val.val)
    (fun i => i.val.property.2)
  intro i j ne
  by_contra! no
  apply anti i.val i.property j.val j.property (fun eq => ne (Subtype.ext eq))
  exact (independent_conditions_compatible_iff G W i.val j.val).mpr no

/-- Martin's axiom for dense families indexed by I, expressed with larger conditions
stronger. The directed subset generates the usual downward-closed generic filter. -/
def MartinAxiomFor (I : Type) : Prop :=
  ∀ (P : Type) [PartialOrder P] [Nonempty P], CommonExtensionCCC P →
    ∀ D : I → Set P, (∀ i p, ∃ q ∈ D i, p ≤ q) →
    ∃ F : Set P, F.Nonempty ∧ (∀ p ∈ F, ∀ q ∈ F, ∃ r ∈ F, p ≤ r ∧ q ≤ r) ∧
      ∀ i, (F ∩ D i).Nonempty

/-- The countable dense-family case is a theorem of ordinary set theory. -/
theorem martinAxiomFor_nat : MartinAxiomFor ℕ := by
  classical
  intro P _ _ _ D dense
  choose ext inside grows using dense
  let chain : ℕ → P := Nat.rec (Classical.arbitrary P) (fun n p => ext n p)
  have step (n : ℕ) : chain n ≤ chain (n+1) := grows n (chain n)
  have mono : Monotone chain := monotone_nat_of_le_succ step
  refine ⟨Set.range chain,⟨_,0,rfl⟩,?_,?_⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact ⟨_,⟨max i j,rfl⟩,mono (le_max_left _ _),mono (le_max_right _ _)⟩
  · intro i
    exact ⟨chain (i+1),⟨i+1,rfl⟩,inside i (chain i)⟩

end OrdinalRay

end SourceIndependentConditionForcing

section SourceFiniteUltrafilterBlockers

namespace OrdinalRay

open Set SimpleGraph Filter

/-- There is a free ultrafilter concentrating on any prescribed infinite vertex set. -/
theorem exists_free_ultrafilter_on {V : Type} (A : Set V) (large : A.Infinite) :
    ∃ U : Ultrafilter V, (U : Filter V) ≤ cofinite ∧ A ∈ U := by
  let L : Filter V := cofinite ⊓ principal A
  have : L.NeBot := by
    apply inf_principal_neBot_iff.mpr
    intro S hS
    by_contra empty
    apply large
    apply (mem_cofinite.mp hS).subset
    intro x hx hxs
    exact empty ⟨x,hxs,hx⟩
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le L
  refine ⟨U,hU.trans inf_le_left,?_⟩
  exact (show (U : Filter V) ≤ principal A from hU.trans inf_le_right) (by simp)

/-- Members of a free filter are infinite. -/
theorem infinite_of_mem_free_ultrafilter {V : Type} (U : Ultrafilter V)
    (free : (U : Filter V) ≤ cofinite) {S : Set V} (hS : S ∈ U) : S.Infinite := by
  intro finite
  have c : Sᶜ ∈ (U : Filter V) := free (mem_cofinite.mpr (by simpa using finite))
  exact (Ultrafilter.compl_mem_iff_notMem.mp c) hS

/-- For each infinite reservoir, one finite set of exceptional vertices suffices for
all finite extension requests. Any finite list disjoint from it leaves infinitely
many reservoir points adjacent to none of the listed vertices. -/
theorem finite_blockers_for_infinite_reservoir {V : Type} (G : SimpleGraph V)
    (rayless : ¬ HasRay G) (A : Set V) (large : A.Infinite) :
    ∃ B : Set V, B.Finite ∧ ∀ F : Finset V, (∀ x ∈ F, x ∉ B) →
      {y ∈ A | ∀ x ∈ F, ¬ G.Adj x y}.Infinite := by
  classical
  obtain ⟨U,free,onA⟩ := exists_free_ultrafilter_on A large
  let B := {x : V | G.neighborSet x ∈ U}
  have finite : B.Finite := finite_large_neighborhoods G rayless (fun S => S ∈ U)
    (fun _ _ h k => infinite_of_mem_free_ultrafilter U free (inter_mem h k))
  refine ⟨B,finite,?_⟩
  intro F safe
  have each (x : V) (hx : x ∈ F) : (G.neighborSet x)ᶜ ∈ U :=
    Ultrafilter.compl_mem_iff_notMem.mpr (safe x hx)
  have common : (⋂ x ∈ F, (G.neighborSet x)ᶜ) ∈ (U : Filter V) :=
    (biInter_finset_mem F).mpr each
  apply infinite_of_mem_free_ultrafilter U free
  apply mem_of_superset (inter_mem onA common)
  rintro y ⟨inA,all⟩
  exact ⟨inA,fun x hx => (Set.mem_iInter.mp (Set.mem_iInter.mp all x) hx)⟩

/-- If the finite-blocker conclusion fails for one infinite reservoir, the graph has a ray. -/
theorem hasRay_of_unavoidable_finite_cover {V : Type} (G : SimpleGraph V)
    (A : Set V) (large : A.Infinite)
    (cover : ∀ B : Set V, B.Finite → ∃ F : Finset V, (∀ x ∈ F, x ∉ B) ∧
      {y ∈ A | ∀ x ∈ F, ¬ G.Adj x y}.Finite) : HasRay G := by
  by_contra rayless
  obtain ⟨B,fin,good⟩ := finite_blockers_for_infinite_reservoir G rayless A large
  obtain ⟨F,safe,bad⟩ := cover B fin
  exact good F safe bad

end OrdinalRay

end SourceFiniteUltrafilterBlockers

section SourceIndependentHittingSets

namespace OrdinalRay

open Set SimpleGraph Filter

/-- A countable-chain-condition generic filter turns local finite extension into
one independent set meeting every prescribed target simultaneously. -/
theorem independent_hitting_set_of_martin {V I : Type} (ma : MartinAxiomFor I)
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (W : Set V) (A : I → Set V)
    (extend : ∀ i (p : IndependentCondition G W),
      ∃ x ∈ W, x ∈ A i ∧ ∀ y ∈ p.val, ¬ G.Adj y x) :
    ∃ S : Set V, S ⊆ W ∧ G.IsIndepSet S ∧ ∀ i, (S ∩ A i).Nonempty := by
  classical
  let D (i : I) : Set (IndependentCondition G W) := {p | ∃ x ∈ p.val, x ∈ A i}
  have dense (i : I) (p : IndependentCondition G W) : ∃ q ∈ D i, p ≤ q := by
    obtain ⟨x,hW,hA,good⟩ := extend i p
    let one : IndependentCondition G W := ⟨{x},by simpa using hW,by simp⟩
    have ok : ∀ y ∈ p.val, ∀ z ∈ one.val, ¬ G.Adj y z := by
      intro y hy z hz
      have eq : z = x := Finset.mem_singleton.mp hz
      exact eq ▸ good y hy
    obtain ⟨q,pq,xq⟩ := (independent_conditions_compatible_iff G W p one).mpr ok
    exact ⟨q,⟨x,xq (Finset.mem_singleton_self _),hA⟩,pq⟩
  obtain ⟨F,_,directed,hits⟩ := ma _ (independent_condition_ccc G rayless W) D dense
  let S := {x : V | ∃ p ∈ F, x ∈ p.val}
  refine ⟨S,?_,(isIndepSet_iff G).mpr ?_,?_⟩
  · rintro x ⟨p,_,hx⟩
    exact p.property.1 hx
  · rintro x ⟨p,hp,hx⟩ y ⟨q,hq,hy⟩ ne
    obtain ⟨r,_,pr,qr⟩ := directed p hp q hq
    exact (isIndepSet_iff G).mp r.property.2 (pr hx) (qr hy) ne
  · intro i
    obtain ⟨p,hp,x,hx,hA⟩ := hits i
    exact ⟨x,⟨p,hp,hx⟩,hA⟩

/-- If the permitted set and each target belong to its associated ultrafilter and
the permitted vertices have small neighborhoods there, every finite condition can
be extended into that target. -/
theorem independent_hitting_set_of_ultrafilters {V I : Type} (ma : MartinAxiomFor I)
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (W : Set V) (A : I → Set V)
    (U : I → Ultrafilter V) (onW : ∀ i, W ∈ U i) (onA : ∀ i, A i ∈ U i)
    (safe : ∀ i x, x ∈ W → G.neighborSet x ∉ U i) :
    ∃ S : Set V, S ⊆ W ∧ G.IsIndepSet S ∧ ∀ i, (S ∩ A i).Nonempty := by
  classical
  apply independent_hitting_set_of_martin ma G rayless W A
  intro i p
  have each (x : V) (hx : x ∈ p.val) : (G.neighborSet x)ᶜ ∈ U i :=
    Ultrafilter.compl_mem_iff_notMem.mpr (safe i x (p.property.1 hx))
  have all : (⋂ x ∈ p.val, (G.neighborSet x)ᶜ) ∈ (U i : Filter V) :=
    (biInter_finset_mem p.val).mpr each
  obtain ⟨x,hx,mem⟩ := Filter.nonempty_of_mem (inter_mem (inter_mem (onW i) (onA i)) all)
  exact ⟨x,hx.1,hx.2,fun y hy => Set.mem_iInter.mp (Set.mem_iInter.mp mem y) hy⟩

/-- The obstruction at each target is finite. Removing their union succeeds whenever
its complement is large in every target filter. -/
theorem independent_hitting_set_of_small_blocker_union {V I : Type} (ma : MartinAxiomFor I)
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (A : I → Set V) (U : I → Ultrafilter V)
    (free : ∀ i, (U i : Filter V) ≤ cofinite) (onA : ∀ i, A i ∈ U i) :
    ∃ B : I → Set V, (∀ i, (B i).Finite) ∧
      ((∀ i, (⋃ j, B j)ᶜ ∈ U i) →
        ∃ S : Set V, S ⊆ (⋃ j, B j)ᶜ ∧ G.IsIndepSet S ∧ ∀ i, (S ∩ A i).Nonempty) := by
  classical
  let B (i : I) := {x : V | G.neighborSet x ∈ U i}
  refine ⟨B,?_,?_⟩
  · intro i
    exact finite_large_neighborhoods G rayless (fun S => S ∈ U i)
      (fun _ _ h k => infinite_of_mem_free_ultrafilter (U i) (free i) (inter_mem h k))
  · intro small
    apply independent_hitting_set_of_ultrafilters ma G rayless _ A U small onA
    intro i x hx bad
    exact hx (Set.mem_iUnion.mpr ⟨i,bad⟩)

end OrdinalRay

end SourceIndependentHittingSets

section SourceUniformReservoirHitting

namespace OrdinalRay

open Set SimpleGraph Filter Cardinal
open scoped Cardinal

/-- A uniform ultrafilter can be concentrated on any set of size at least the
specified regular cardinal. The ultrafilter contains all sets of small complement. -/
theorem uniform_ultrafilter_on_reservoir {V : Type} {κ : Cardinal} (reg : κ.IsRegular)
    (A : Set V) (large : κ ≤ #A) :
    ∃ U : Ultrafilter V, (U : Filter V) ≤ cocardinal V reg ∧ A ∈ U := by
  let L := cocardinal V reg ⊓ principal A
  have : L.NeBot := cocardinal_inf_principal_neBot_iff.mpr large
  obtain ⟨U,sub⟩ := Ultrafilter.exists_le L
  exact ⟨U,sub.trans inf_le_left,
    (show (U : Filter V) ≤ principal A from sub.trans inf_le_right) (by simp)⟩

/-- Martin's axiom for the actual number of requests yields one independent set
meeting every reservoir. Each reservoir may have an arbitrary position and arbitrary
overlap with the others; its cardinality must reach a regular cardinal greater
than the number of requests. -/
theorem independent_hitting_large_reservoirs {V I : Type} (ma : MartinAxiomFor I)
    {κ : Cardinal} (reg : κ.IsRegular) (width : #I < κ)
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (A : I → Set V) (large : ∀ i, κ ≤ #(A i)) :
    ∃ S : Set V, G.IsIndepSet S ∧ ∀ i, (S ∩ A i).Nonempty := by
  classical
  choose U uniform onA using fun i => uniform_ultrafilter_on_reservoir reg (A i) (large i)
  have free (i : I) : (U i : Filter V) ≤ cofinite := by
    apply (uniform i).trans
    intro T hT
    have h := (mem_cofinite.mp hT).compl_mem_cocardinal (hreg := reg)
    simpa using h
  obtain ⟨B,finite,hit⟩ := independent_hitting_set_of_small_blocker_union ma G rayless A U free onA
  have clean : (⋃ j, B j)ᶜ ∈ cocardinal V reg := by
    rw [Set.compl_iUnion]
    exact (cardinal_iInter_mem width).mpr (fun j => (finite j).compl_mem_cocardinal)
  obtain ⟨S,_,ind,targets⟩ := hit (fun i => uniform i clean)
  exact ⟨S,ind,targets⟩

/-- In ZFC every countable sequence of uncountable reservoirs in a rayless graph
can be met by one independent set. No local bound on degrees is needed. -/
theorem independent_hitting_countably_many_uncountable_sets {V : Type} (G : SimpleGraph V)
    (rayless : ¬ HasRay G) (A : ℕ → Set V) (large : ∀ i, ¬ (A i).Countable) :
    ∃ S : Set V, G.IsIndepSet S ∧ ∀ i, (S ∩ A i).Nonempty := by
  apply independent_hitting_large_reservoirs martinAxiomFor_nat Cardinal.isRegular_aleph_one
    (by simp) G rayless A
  intro i
  exact not_lt.mp (fun h => large i (Cardinal.le_aleph0_iff_set_countable.mp
    (Cardinal.lt_aleph_one_iff.mp h)))

end OrdinalRay

end SourceUniformReservoirHitting

section SourceMultipleReservoirWitnesses

namespace OrdinalRay

open Set SimpleGraph Filter Cardinal
open scoped Cardinal

/-- Reindex a dense family along a surjection. -/
theorem martinAxiomFor_of_surjective {I J : Type} (ma : MartinAxiomFor I) (f : I → J)
    (onto : Function.Surjective f) : MartinAxiomFor J := by
  intro P _ _ ccc D dense
  obtain ⟨F,nonempty,directed,hit⟩ := ma P ccc (fun i => D (f i)) (fun i => dense (f i))
  refine ⟨F,nonempty,directed,?_⟩
  intro j
  obtain ⟨i,rfl⟩ := onto j
  exact hit i

/-- Countably many dense requirements are always simultaneously attainable. -/
theorem martinAxiomFor_countable (I : Type) [Countable I] [Nonempty I] : MartinAxiomFor I := by
  obtain ⟨f,onto⟩ := exists_surjective_nat I
  exact martinAxiomFor_of_surjective martinAxiomFor_nat f onto

/-- Each large reservoir contains a full set of independently chosen representatives
of a prescribed target cardinality. The slices used for different reservoirs may overlap. -/
theorem independent_many_per_large_reservoir {V I J : Type} (ma : MartinAxiomFor (I × J))
    {κ : Cardinal} (reg : κ.IsRegular) (width : #(I × J) < κ) (copies : #J ≤ κ)
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (A : I → Set V) (large : ∀ i, κ ≤ #(A i)) :
    ∃ S : Set V, G.IsIndepSet S ∧ ∀ i, #J ≤ #(S ∩ A i : Set V) := by
  classical
  let K := κ.ord.ToType
  have mkK : #K = κ := by simp [K]
  have capacity : #(J × K) ≤ κ := by
    simp only [Cardinal.mk_prod,Cardinal.lift_id,mkK]
    calc
      #J * κ ≤ κ * κ := by gcongr
      _ = κ := Cardinal.mul_eq_self reg.aleph0_le
  let e (i : I) : J × K ↪ A i := Classical.choice ((Cardinal.le_def _ _).mp (capacity.trans (large i)))
  let T (r : I × J) : Set V := Set.range (fun k : K => (e r.1 (r.2,k)).val)
  have big (r : I × J) : κ ≤ #(T r) := by
    let embed (k : K) : T r := ⟨(e r.1 (r.2,k)).val,k,rfl⟩
    have inj : Function.Injective embed := by
      intro k l eq
      have v : (e r.1 (r.2,k)).val = (e r.1 (r.2,l)).val := congrArg (fun z : T r => z.val) eq
      have same : e r.1 (r.2,k) = e r.1 (r.2,l) := Subtype.ext v
      exact congrArg Prod.snd ((e r.1).injective same)
    exact mkK ▸ Cardinal.mk_le_of_injective inj
  obtain ⟨S,ind,hits⟩ := independent_hitting_large_reservoirs ma reg width G rayless T big
  have found (i : I) (j : J) : ∃ k : K, (e i (j,k)).val ∈ S := by
    obtain ⟨x,hx,k,eq⟩ := hits (i,j)
    subst x
    exact ⟨k,hx⟩
  choose atIndex lands using found
  refine ⟨S,ind,?_⟩
  intro i
  let g (j : J) : (S ∩ A i : Set V) :=
    ⟨(e i (j,atIndex i j)).val,lands i j,(e i (j,atIndex i j)).property⟩
  have inj : Function.Injective g := by
    intro j l eq
    have v : (e i (j,atIndex i j)).val = (e i (l,atIndex i l)).val :=
      congrArg (fun z : (S ∩ A i : Set V) => z.val) eq
    have same : e i (j,atIndex i j) = e i (l,atIndex i l) := Subtype.ext v
    exact congrArg Prod.fst ((e i).injective same)
  exact Cardinal.mk_le_of_injective inj

/-- One independent set meets every member of any countable sequence of uncountable
sets infinitely often, with no bound on the degrees in the original graph. -/
theorem independently_hit_uncountable_sets_infinitely {V : Type} (G : SimpleGraph V)
    (rayless : ¬ HasRay G) (A : ℕ → Set V) (large : ∀ i, ¬ (A i).Countable) :
    ∃ S : Set V, G.IsIndepSet S ∧ ∀ i, (S ∩ A i).Infinite := by
  have size (i : ℕ) : ℵ₁ ≤ #(A i) := not_lt.mp (fun h => large i
    (Cardinal.le_aleph0_iff_set_countable.mp (Cardinal.lt_aleph_one_iff.mp h)))
  obtain ⟨S,ind,inside⟩ := independent_many_per_large_reservoir
    (martinAxiomFor_countable (ℕ × ℕ)) Cardinal.isRegular_aleph_one (by simp) (by simp)
    G rayless A size
  refine ⟨S,ind,fun i => ?_⟩
  intro fin
  exact (not_lt_of_ge (inside i)) (by simpa using Set.Finite.lt_aleph0 fin)

end OrdinalRay

end SourceMultipleReservoirWitnesses

section SourceIndependentTupleSlices

namespace OrdinalRay

open Set SimpleGraph Cardinal
open scoped Cardinal

/-- A conflict between two tuples is an edge joining some two of their entries. -/
def tupleConflicts {V I J : Type} (G : SimpleGraph V) (p : J → I → V) : SimpleGraph J where
  Adj x y := x ≠ y ∧ ∃ a b, G.Adj (p x a) (p y b)
  symm := ⟨fun _ _ ⟨ne,a,b,h⟩ => ⟨ne.symm,b,a,h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Pair conflicts between independent tuples of a fixed finite shape admit no infinite clique. -/
theorem tupleConflicts_no_infinite_clique {V I J : Type} [Finite I]
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (p : J → I → V)
    (within : ∀ j a b, ¬ G.Adj (p j a) (p j b)) :
    ¬ ∃ e : ℕ → J, Function.Injective e ∧ ∀ x y, x < y → (tupleConflicts G p).Adj (e x) (e y) := by
  rintro ⟨e,_,clique⟩
  obtain ⟨f,inj,avoid⟩ := infinite_jointly_independent_tuples G rayless (fun n => p (e n)) (fun n => within (e n))
  have edge : (tupleConflicts G p).Adj (e (f 0)) (e (f 1)) := by
    rcases lt_trichotomy (f 0) (f 1) with lt | eq | gt
    · exact clique _ _ lt
    · exact (Nat.zero_ne_one (inj eq)).elim
    · exact (clique _ _ gt).symm
  obtain ⟨a,b,h⟩ := edge.2
  exact avoid 0 1 a b h

/-- For any infinite cardinal κ, infinitely many private points per slice suffice
to construct κ independent tuples. Distinct slices have distinct entries in each row. -/
theorem independent_tuple_slices {V I : Type} [Finite I] {κ : Cardinal} (inf : ℵ₀ ≤ κ)
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (A : I → Set V) (large : ∀ i, κ ≤ #(A i)) :
    ∃ p : κ.ord.ToType → I → V, (∀ k i, p k i ∈ A i) ∧
      (∀ i, Function.Injective (fun k => p k i)) ∧ ∀ k i j, ¬ G.Adj (p k i) (p k j) := by
  classical
  cases isEmpty_or_nonempty I with
  | inl empty => exact ⟨fun _ i => isEmptyElim i,fun _ i => isEmptyElim i,
      fun i => isEmptyElim i,fun _ i => isEmptyElim i⟩
  | inr inhabited =>
    let K := κ.ord.ToType
    have size : #K = κ := by simp [K]
    have cap : #(K × ℕ) ≤ κ := by
      simp only [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.mk_nat,size]
      exact Cardinal.mul_le_of_le inf le_rfl inf
    let e (i : I) : K × ℕ ↪ A i := Classical.choice ((Cardinal.le_def _ _).mp (cap.trans (large i)))
    let T (k : K) (i : I) := Set.range (fun n : ℕ => (e i (k,n)).val)
    have enough (k : K) (i : I) : ℵ₀ ≤ #(T k i) := by
      let g (n : ℕ) : T k i := ⟨(e i (k,n)).val,n,rfl⟩
      have gi : Function.Injective g := by
        intro a b h
        have v : (e i (k,a)).val = (e i (k,b)).val := congrArg (fun z : T k i => z.val) h
        exact congrArg Prod.snd ((e i).injective (Subtype.ext v))
      simpa only [Cardinal.mk_nat] using Cardinal.mk_le_of_injective gi
    have chosen (k : K) := independent_hitting_large_reservoirs (martinAxiomFor_countable I)
      Cardinal.isRegular_aleph0 (Cardinal.lt_aleph0_iff_finite.mpr inferInstance) G rayless (T k) (enough k)
    choose S independent visit using chosen
    have pick (k : K) (i : I) : ∃ n : ℕ, (e i (k,n)).val ∈ S k := by
      obtain ⟨x,h,n,rfl⟩ := visit k i
      exact ⟨n,h⟩
    choose n selected using pick
    refine ⟨fun k i => (e i (k,n k i)).val, fun k i => (e i _).property,?_,?_⟩
    · intro i a b h
      exact congrArg Prod.fst ((e i).injective (Subtype.ext h))
    · intro k i j edge
      exact (isIndepSet_iff G).mp (independent k) (selected k i) (selected k j) edge.ne edge

end OrdinalRay

#print axioms OrdinalRay.tupleConflicts_no_infinite_clique
#print axioms OrdinalRay.independent_tuple_slices
end SourceIndependentTupleSlices

section SourceRegularCliqueSelection

/-! The regular-cardinal Erdős–Dushnik–Miller argument on arbitrary vertex types. -/

namespace OrdinalRay

open Cardinal Ordinal SimpleGraph
open scoped Cardinal

universe u

/-- If a positive set always has a vertex with a positive neighborhood inside
it, iterating the neighborhoods constructs an infinite clique. -/
theorem clique_from_large_neighborhoods {V : Type u} (G : SimpleGraph V)
    (large : Set V → Prop) (start : large Set.univ)
    (extend : ∀ S, large S → ∃ x ∈ S, large (S ∩ G.neighborSet x)) :
    ∃ f : ℕ → V, Function.Injective f ∧ ∀ i j, i < j → G.Adj (f i) (f j) := by
  classical
  let St := {S : Set V // large S}
  let pick (s : St) := (extend s.val s.property).choose
  have spec (s : St) : pick s ∈ s.val ∧ large (s.val ∩ G.neighborSet (pick s)) :=
    (extend s.val s.property).choose_spec
  let next (s : St) : St := ⟨s.val ∩ G.neighborSet (pick s), (spec s).2⟩
  let seq : ℕ → St := Nat.rec ⟨Set.univ, start⟩ (fun _ s => next s)
  let f (n : ℕ) := pick (seq n)
  have anti : Antitone (fun n => (seq n).val) := antitone_nat_of_succ_le (fun _ _ h => h.1)
  have edge (i j : ℕ) (ij : i < j) : G.Adj (f i) (f j) := by
    have h : f j ∈ (seq (i+1)).val := anti (Nat.succ_le_of_lt ij) (spec (seq j)).1
    exact h.2
  refine ⟨f, ?_, edge⟩
  intro i j eq
  rcases lt_trichotomy i j with lt | same | gt
  · have h := edge i j lt
    rw [eq] at h
    exact (G.loopless.irrefl _ h).elim
  · exact same
  · have h := edge j i gt
    rw [eq] at h
    exact (G.loopless.irrefl _ h).elim

/-- In a graph with no infinite clique, some subset of the prescribed infinite
size has all its relative neighborhoods strictly below that size. -/
theorem sparse_large_set {V : Type u} (G : SimpleGraph V) (c : Cardinal.{u}) (size : c ≤ #V)
    (no_clique : ¬ ∃ f : ℕ → V, Function.Injective f ∧ ∀ i j, i < j → G.Adj (f i) (f j)) :
    ∃ A : Set V, c ≤ #A ∧ ∀ x ∈ A, #(A ∩ G.neighborSet x : Set V) < c := by
  classical
  by_contra none
  apply no_clique
  apply clique_from_large_neighborhoods G (fun S => c ≤ #S) (by simpa using size)
  intro A large
  by_contra dead
  apply none
  refine ⟨A, large, ?_⟩
  intro x hx
  by_contra! heavy
  exact dead ⟨x, hx, heavy⟩

/-- A regular cardinal of vertices in a graph without an infinite clique
supports an independent injection indexed by the full initial ordinal. -/
theorem regular_independent_or_clique {V : Type u} (G : SimpleGraph V)
    (c : Cardinal.{u}) (hc : c.IsRegular) (size : c ≤ #V)
    (no_clique : ¬ ∃ f : ℕ → V, Function.Injective f ∧ ∀ i j, i < j → G.Adj (f i) (f j)) :
    ∃ f : c.ord.ToType → V, Function.Injective f ∧ ∀ i j, i < j → ¬ G.Adj (f i) (f j) := by
  classical
  obtain ⟨A, large, thin⟩ := sparse_large_set G c size no_clique
  let blocked (x : A) : Set V := insert x.val (A ∩ G.neighborSet x.val)
  have small (x : A) : #(blocked x) < c := by
    apply Cardinal.mk_insert_le.trans_lt
    rw [add_comm]
    exact Cardinal.one_add_lt_of_lt hc.aleph0_le (thin x.val x.property)
  let I := c.ord.ToType
  have chooseNext (i : I) (prev : ∀ j : I, j < i → A) :
      ∃ y : A, ∀ j hj, y.val ∉ blocked (prev j hj) := by
    let U : Set V := ⋃ j : Set.Iio i, blocked (prev j.val j.property)
    have short : #(Set.Iio i : Set I) < c := by
      have h := Cardinal.mk_Iio_lt i (by change (#c.ord.ToType).ord = typeLT c.ord.ToType; simp)
      simpa only [I, Cardinal.mk_toType, Cardinal.card_ord] using h
    have bound : #U < c :=
      (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hc short).2 (fun j => small _)
    by_contra none
    have sub : A ⊆ U := by
      intro x hx
      by_contra outside
      apply none
      refine ⟨⟨x,hx⟩, ?_⟩
      intro j hj mem
      exact outside (Set.mem_iUnion.mpr ⟨⟨j,hj⟩,mem⟩)
    exact bound.not_ge (large.trans (Cardinal.mk_subtype_le_of_subset sub))
  let pick (i : I) (prev : ∀ j : I, j < i → A) := (chooseNext i prev).choose
  let seq : I → A := wellFounded_lt.fix pick
  have eqn (i : I) : seq i = pick i (fun j _ => seq j) := WellFounded.fix_eq _ _ _
  have avoids (i : I) : ∀ j, j < i → (seq i).val ∉ blocked (seq j) := by
    let P (x : A) := ∀ j, j < i → x.val ∉ blocked (seq j)
    change P (seq i)
    exact (congrArg P (eqn i)).mpr (chooseNext i (fun j _ => seq j)).choose_spec
  have ne (i j : I) (lt : i < j) : (seq i).val ≠ (seq j).val := by
    intro eq
    apply avoids j i lt
    exact Set.mem_insert_iff.mpr (Or.inl eq.symm)
  refine ⟨fun i => (seq i).val, ?_, ?_⟩
  · intro i j eq
    rcases lt_trichotomy i j with lt | same | gt
    · exact (ne i j lt eq).elim
    · exact same
    · exact (ne j i gt eq.symm).elim
  · intro i j lt edge
    exact avoids j i lt (Set.mem_insert_iff.mpr (Or.inr ⟨(seq j).property, edge⟩))

end OrdinalRay

end SourceRegularCliqueSelection

section SourceSingularCardinalLayers

/-! Cardinal bounds for constructing an independent set at a singular cardinal. -/

namespace OrdinalRay

open Cardinal Ordinal Set
open scoped Cardinal

universe u

/-- A cofinal list of smaller cardinals indexed by the cofinality of the initial ordinal. -/
theorem cofinal_cardinal_layers (c : Cardinal.{u}) :
    ∃ d : c.ord.cof.ord.ToType → Cardinal.{u}, (∀ i, d i < c) ∧
      ∀ t < c, ∃ i, t ≤ d i := by
  obtain ⟨f, hf⟩ := Ordinal.exists_isFundamentalSeq (o := c.ord) rfl
  let d (i : c.ord.cof.ord.ToType) := (f i.toOrd).val.card
  refine ⟨d, fun i => Cardinal.lt_ord.mp (f i.toOrd).property, ?_⟩
  intro t ht
  let a : Set.Iio c.ord := ⟨t.ord, Cardinal.ord_lt_ord.mpr ht⟩
  obtain ⟨_, ⟨j, rfl⟩, h⟩ := hf.isCofinal_range a
  refine ⟨Ordinal.ToType.mk j, ?_⟩
  have hcard : t.ord.card ≤ (f j).val.card := Ordinal.card_le_card h
  simpa [d, Ordinal.ToType.toOrd] using hcard

/-- A union of fewer than the cofinality many small sets is still small,
including at singular cardinals. -/
theorem union_below_cofinality {V I : Type u} (c : Cardinal.{u}) (inf : ℵ₀ ≤ c)
    (width : #I < c.ord.cof) (sets : I → Set V) (small : ∀ i, #(sets i) < c) :
    #(⋃ i, sets i) < c :=
  (Cardinal.mk_iUnion_le sets).trans_lt
    (Cardinal.mul_lt_of_lt inf (width.trans_le (Ordinal.cof_ord_le c))
      (Cardinal.iSup_lt_of_lt_cof_ord width small))

/-- Deleting fewer than c vertices leaves c vertices in an initially large set. -/
theorem large_after_deletion {V : Type u} (c : Cardinal.{u}) (inf : ℵ₀ ≤ c)
    (A U : Set V) (large : c ≤ #A) (small : #U < c) : c ≤ #(A \ U : Set V) := by
  by_contra! h
  exact (Cardinal.add_lt_of_lt inf h small).not_ge
    (large.trans (Cardinal.le_mk_sdiff_add_mk A U))

/-- If a large set is a union of fewer than c bounded-degree layers, some
layer has cardinality at least any prescribed smaller cardinal. -/
theorem large_layer_of_cover {V I : Type u} (c t : Cardinal.{u}) (inf : ℵ₀ ≤ c)
    (width : #I < c) (target : t < c) (A : Set V) (large : c ≤ #A)
    (parts : I → Set V) (cover : A ⊆ ⋃ i, parts i) : ∃ i, t ≤ #(parts i) := by
  by_contra! none
  have sup_bound : (⨆ i, #(parts i)) ≤ t := ciSup_le' (fun i => (none i).le)
  exact ((Cardinal.mk_iUnion_le parts).trans_lt
    (Cardinal.mul_lt_of_lt inf width (sup_bound.trans_lt target))).not_ge
    (large.trans (Cardinal.mk_le_mk_of_subset cover))

/-- At singular c, any c-sized family of points of individual degree below c
has a uniformly degree-bounded subfamily of any prescribed smaller size. -/
theorem bounded_degree_layer {V : Type u} (c t : Cardinal.{u}) (hc : c.IsSingular)
    (target : t < c) (A : Set V) (large : c ≤ #A) (degree : V → Cardinal.{u})
    (thin : ∀ x ∈ A, degree x < c) :
    ∃ (D : Cardinal.{u}) (B : Set V), D < c ∧ B ⊆ A ∧ t ≤ #B ∧ ∀ x ∈ B, degree x ≤ D := by
  obtain ⟨d, small, cofinal⟩ := cofinal_cardinal_layers c
  let parts (i : c.ord.cof.ord.ToType) : Set V := {x | x ∈ A ∧ degree x ≤ d i}
  have width : #c.ord.cof.ord.ToType < c := by simpa using hc.cof_ord_lt
  have cover : A ⊆ ⋃ i, parts i := by
    intro x hx
    obtain ⟨i, hi⟩ := cofinal (degree x) (thin x hx)
    exact Set.mem_iUnion.mpr ⟨i, hx, hi⟩
  obtain ⟨i, hi⟩ := large_layer_of_cover c t hc.aleph0_le width target A large parts cover
  exact ⟨d i, parts i, small i, fun _ h => h.1, hi, fun _ h => h.2⟩

end OrdinalRay

end SourceSingularCardinalLayers

section SourceSingularIndependentPiece

/-! Independent subsets with small total forbidden neighborhood at singular cardinals. -/

namespace OrdinalRay

open Set Cardinal Ordinal SimpleGraph
open scoped Cardinal

universe u

/-- After removing a small set, one can select any smaller requested size
of independent vertices whose entire union of forbidden sets is still small.
The forbidden sets may be specified independently of the graph. -/
theorem singular_independent_piece {V : Type u} (G : SimpleGraph V)
    (c : Cardinal.{u}) (hc : c.IsSingular) (A : Set V) (large : c ≤ #A)
    (noClique : ¬ ∃ f : ℕ → V, Function.Injective f ∧ ∀ i j, i < j → G.Adj (f i) (f j))
    (blocked : V → Set V) (thin : ∀ x ∈ A, #(blocked x) < c)
    (U : Set V) (removed : #U < c) (t : Cardinal.{u}) (request : t < c) :
    ∃ X : Set V, X ⊆ A \ U ∧ t ≤ #X ∧ G.IsIndepSet X ∧ #(⋃ x : X, blocked x.val) < c := by
  classical
  have uncountable : ℵ₀ < c := hc.aleph0_le.lt_of_ne (by
    intro h
    subst c
    exact Cardinal.not_isSingular_aleph0 hc)
  let goalCard := Order.succ (max t ℵ₀)
  have regular : goalCard.IsRegular := Cardinal.isRegular_succ (le_max_right t ℵ₀)
  have below : goalCard < c := hc.isSuccLimit.succ_lt (max_lt request uncountable)
  have large' := large_after_deletion c hc.aleph0_le A U large removed
  obtain ⟨D, B, smallD, sub, largeB, bound⟩ := bounded_degree_layer c goalCard hc below
    (A \ U) large' (fun x => #(blocked x)) (fun x hx => thin x hx.1)
  let P := G.induce B
  have noClique' : ¬ ∃ f : ℕ → B, Function.Injective f ∧ ∀ i j, i < j → P.Adj (f i) (f j) := by
    rintro ⟨f, inject, edges⟩
    exact noClique ⟨fun n => (f n).val, Subtype.val_injective.comp inject, edges⟩
  obtain ⟨f, inject, apart⟩ := regular_independent_or_clique P goalCard regular largeB noClique'
  let g (i : goalCard.ord.ToType) : V := (f i).val
  have inj : Function.Injective g := Subtype.val_injective.comp inject
  let X := Set.range g
  have cardX : #X = goalCard := by
    rw [show X = Set.range g from rfl, Cardinal.mk_range_eq g inj, Cardinal.mk_toType, Cardinal.card_ord]
  have inB : X ⊆ B := by
    rintro x ⟨i,rfl⟩
    exact (f i).property
  refine ⟨X, inB.trans sub, ?_, ?_, ?_⟩
  · rw [cardX]
    exact (le_max_left t ℵ₀).trans (Order.le_succ _)
  · apply (isIndepSet_iff G).2
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne edge
    rcases lt_trichotomy i j with less | same | greater
    · exact apart _ _ less edge
    · exact ne (congrArg g same)
    · exact apart _ _ greater edge.symm
  · have bound' : (⨆ x : X, #(blocked x.val)) ≤ D := ciSup_le' (fun x => bound x (inB x.property))
    exact (Cardinal.mk_iUnion_le (fun x : X => blocked x.val)).trans_lt
      (Cardinal.mul_lt_of_lt hc.aleph0_le (cardX.le.trans_lt below) (bound'.trans_lt smallD))

end OrdinalRay

end SourceSingularIndependentPiece

section SourceSingularCliqueSelection

/-! The singular-cardinal case of the Erdős–Dushnik–Miller theorem.
At stage i a whole independent set is chosen, with a small total neighborhood.
Only fewer than the cofinality many earlier neighborhoods must be excluded. -/

namespace OrdinalRay

open Set Cardinal Ordinal SimpleGraph
open scoped Cardinal

universe u

theorem singular_independent_set {V : Type u} (G : SimpleGraph V)
    (c : Cardinal.{u}) (hc : c.IsSingular) (size : c ≤ #V)
    (noClique : ¬ ∃ f : ℕ → V, Function.Injective f ∧ ∀ i j, i < j → G.Adj (f i) (f j)) :
    ∃ S : Set V, c ≤ #S ∧ G.IsIndepSet S := by
  classical
  obtain ⟨A, large, thin⟩ := sparse_large_set G c size noClique
  obtain ⟨d, small, cofinal⟩ := cofinal_cardinal_layers c
  let I := c.ord.cof.ord.ToType
  let N (x : V) := A ∩ G.neighborSet x
  let forbidden (X : Set V) : Set V := ⋃ x : X, N x.val
  let Part := {X : Set V // X ⊆ A ∧ G.IsIndepSet X ∧ #(forbidden X) < c}
  have next (i : I) (prev : ∀ j : I, j < i → Part) :
      ∃ X : Part, d i ≤ #X.val ∧
        ∀ j h, ∀ x ∈ X.val, x ∉ forbidden (prev j h).val := by
    let J := ↥(Set.Iio i)
    let U : Set V := ⋃ j : J, forbidden (prev j.val j.property).val
    have width : #J < c.ord.cof := by
      have h := Cardinal.mk_Iio_lt i
        (by change (#c.ord.cof.ord.ToType).ord = typeLT c.ord.cof.ord.ToType; simp)
      exact h.trans_eq (show #I = c.ord.cof by simp [I])
    have removed : #U < c := union_below_cofinality c hc.aleph0_le width
      (fun j : J => forbidden (prev j.val j.property).val) (fun j => (prev j.val j.property).property.2.2)
    obtain ⟨X, sub, cardX, indep, cost⟩ :=
      singular_independent_piece G c hc A large noClique N thin U removed (d i) (small i)
    refine ⟨⟨X, fun x hx => (sub hx).1, indep, cost⟩, cardX, ?_⟩
    intro j h x hx hits
    exact (sub hx).2 (Set.mem_iUnion.mpr ⟨⟨j,h⟩, hits⟩)
  let pick (i : I) (prev : ∀ j : I, j < i → Part) := (next i prev).choose
  let seq : I → Part := wellFounded_lt.fix pick
  have eqn (i : I) : seq i = pick i (fun j _ => seq j) := WellFounded.fix_eq _ _ _
  have spec (i : I) : d i ≤ #(seq i).val ∧
      ∀ j : I, j < i → ∀ x ∈ (seq i).val, x ∉ forbidden (seq j).val := by
    let P (X : Part) := d i ≤ #X.val ∧ ∀ j : I, j < i → ∀ x ∈ X.val, x ∉ forbidden (seq j).val
    change P (seq i)
    exact (congrArg P (eqn i)).mpr (next i (fun j _ => seq j)).choose_spec
  let S : Set V := ⋃ i : I, (seq i).val
  have cross (i j : I) (ij : i < j) {x y : V} (hx : x ∈ (seq i).val)
      (hy : y ∈ (seq j).val) : ¬ G.Adj x y := by
    intro edge
    apply (spec j).2 i ij y hy
    exact Set.mem_iUnion.mpr ⟨⟨x,hx⟩, (seq j).property.1 hy, edge⟩
  refine ⟨S, ?_, (isIndepSet_iff G).2 ?_⟩
  · by_contra! tooSmall
    obtain ⟨i, hi⟩ := cofinal (Order.succ (#S)) (hc.isSuccLimit.succ_lt tooSmall)
    exact (Order.lt_succ (#S)).not_ge (hi.trans ((spec i).1.trans
      (Cardinal.mk_le_mk_of_subset (Set.subset_iUnion (fun j : I => (seq j).val) i))))
  · intro x hx y hy ne
    obtain ⟨i, ix⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j, jy⟩ := Set.mem_iUnion.mp hy
    rcases lt_trichotomy i j with before | same | after
    · exact cross i j before ix jy
    · subst j
      exact ((isIndepSet_iff G).1 (seq i).property.2.1) ix jy ne
    · exact fun edge => cross j i after jy ix edge.symm

/-- Every infinite cardinal has the graph partition relation κ → (κ, ω)². -/
theorem cardinal_independent_or_clique {V : Type u} (G : SimpleGraph V)
    (c : Cardinal.{u}) (hc : ℵ₀ ≤ c) (size : c ≤ #V)
    (noClique : ¬ ∃ f : ℕ → V, Function.Injective f ∧ ∀ i j, i < j → G.Adj (f i) (f j)) :
    ∃ f : c.ord.ToType → V, Function.Injective f ∧ ∀ i j, i < j → ¬ G.Adj (f i) (f j) := by
  rcases Cardinal.isRegular_or_isSingular hc with regular | singular
  · exact regular_independent_or_clique G c regular size noClique
  · obtain ⟨S, large, indep⟩ := singular_independent_set G c singular size noClique
    obtain ⟨e⟩ := (Cardinal.le_def c.ord.ToType S).mp (by simpa using large)
    refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, ?_⟩
    intro i j ij
    apply ((isIndepSet_iff G).1 indep) (e i).property (e j).property
    intro eq
    exact ij.ne (e.injective (Subtype.ext eq))

end OrdinalRay

end SourceSingularCliqueSelection

section SourceFiniteCardinalReservoirs

namespace OrdinalRay

open Set SimpleGraph Cardinal
open scoped Cardinal

/-- In ZFC a single independent set of a rayless graph meets every member of
any finite family in at least κ vertices, for every infinite κ, including singular κ.
The input reservoirs may overlap arbitrarily. -/
theorem independently_hit_finite_reservoirs_in_full_cardinality {V I : Type} [Finite I]
    {κ : Cardinal} (inf : ℵ₀ ≤ κ) (G : SimpleGraph V) (rayless : ¬ HasRay G)
    (A : I → Set V) (large : ∀ i, κ ≤ #(A i)) :
    ∃ S : Set V, G.IsIndepSet S ∧ ∀ i, κ ≤ #(S ∩ A i : Set V) := by
  classical
  obtain ⟨p,inside,distinct,within⟩ := independent_tuple_slices inf G rayless A large
  let K := κ.ord.ToType
  have size : #K = κ := by simp [K]
  obtain ⟨f,inj,apart⟩ := cardinal_independent_or_clique (tupleConflicts G p) κ inf size.ge
    (tupleConflicts_no_infinite_clique G rayless p within)
  let S : Set V := Set.range (fun z : K × I => p (f z.1) z.2)
  refine ⟨S,(isIndepSet_iff G).mpr ?_,?_⟩
  · rintro _ ⟨⟨k,i⟩,rfl⟩ _ ⟨⟨l,j⟩,rfl⟩ _ edge
    rcases lt_trichotomy k l with h|rfl|h
    · exact apart k l h ⟨inj.ne h.ne,i,j,edge⟩
    · exact within _ i j edge
    · exact apart l k h ⟨inj.ne h.ne,j,i,edge.symm⟩
  · intro i
    let g (k : K) : (S ∩ A i : Set V) := ⟨p (f k) i,⟨(k,i),rfl⟩,inside _ _⟩
    have gi : Function.Injective g := fun _ _ eq => inj (distinct i (congrArg Subtype.val eq))
    exact size ▸ Cardinal.mk_le_of_injective gi

end OrdinalRay

#print axioms OrdinalRay.independently_hit_finite_reservoirs_in_full_cardinality
end SourceFiniteCardinalReservoirs

section SourceSeparatedFiniteImages

namespace OrdinalRay

open Set Cardinal
open scoped Cardinal

/-- A finite-valued map has two full cross-free rows whenever the smaller
row has cardinality below the cofinality of the larger target. -/
theorem cross_free_rows_of_cofinality_gap {V : Type} (A B : Set V) (κ : Cardinal)
    (infinite : ℵ₀ ≤ #A) (gap : #A < κ.ord.cof) (big : κ ≤ #B) (F : V → Finset V) :
    ∃ C D : Set V, C ⊆ A ∧ D ⊆ B ∧ #A ≤ #C ∧ κ ≤ #D ∧
      ∀ x ∈ C, ∀ y ∈ D, x ≠ y ∧ y ∉ F x ∧ x ∉ F y := by
  classical
  let _ : Infinite A := Cardinal.aleph0_le_mk_iff.mp infinite
  have infκ : ℵ₀ ≤ κ := infinite.trans (gap.le.trans (Ordinal.cof_ord_le κ))
  let footprint (a : A) : Set V := ↑(insert a.val (F a.val) : Finset V)
  let U := ⋃ a : A, footprint a
  have small : #U < κ := union_below_cofinality κ infκ gap footprint (fun a =>
    ((Finset.finite_toSet _).lt_aleph0).trans_le infκ)
  have plenty : κ ≤ #(B \ U : Set V) := large_after_deletion κ infκ B U big small
  let pattern (y : (B \ U : Set V)) : Finset A := (F y.val).subtype (fun x => x ∈ A)
  have few : #(Finset A) < κ.ord.cof := (Cardinal.mk_finset_of_infinite A).trans_lt gap
  obtain ⟨P,D,sub,card,constant⟩ := Cardinal.infinite_pigeonhole_set pattern κ plenty infκ few
  let bad : Set V := Subtype.val '' (P : Set A)
  have finite : bad.Finite := P.finite_toSet.image Subtype.val
  refine ⟨A \ bad,D,(fun _ h => h.1),fun y hy => (sub hy).1,
    large_after_deletion (#A) infinite A bad le_rfl (finite.lt_aleph0.trans_le infinite),card,?_⟩
  intro x hx y hy
  let a : A := ⟨x,hx.1⟩
  have outside : y ∉ footprint a := fun h => (sub hy).2 (Set.mem_iUnion.mpr ⟨a,h⟩)
  refine ⟨fun eq => outside (by simp [footprint, a, ← eq]),fun h => outside (Finset.mem_insert_of_mem h),?_⟩
  intro h
  have occ : a ∈ pattern ⟨y,sub hy⟩ := Finset.mem_subtype.mpr h
  rw [constant hy] at occ
  exact hx.2 ⟨a,occ,rfl⟩

end OrdinalRay


end SourceSeparatedFiniteImages

section SourceSeparatedRaylessReservoirs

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

/-- Two reservoirs may have different infinite target sizes. When the cardinal
of the smaller row is below the larger target's cofinality, a single independent
set retains the full size of the small row and the requested size of the large one. -/
theorem independent_mixed_pair_of_cofinality_gap {V : Type} (G : SimpleGraph V) (rayless : ¬ HasRay G)
    (A B : Set V) (κ : Cardinal) (inf : ℵ₀ ≤ #A) (gap : #A < κ.ord.cof) (large : κ ≤ #B) :
    ∃ S : Set V, G.IsIndepSet S ∧ #A ≤ #(S ∩ A : Set V) ∧ κ ≤ #(S ∩ B : Set V) := by
  have one (T : Set V) (c : Cardinal) (infinite : ℵ₀ ≤ c) (plenty : c ≤ #T) :
      ∃ X : Set V, X ⊆ T ∧ G.IsIndepSet X ∧ c ≤ #X := by
    obtain ⟨S,ind,hit⟩ := independently_hit_finite_reservoirs_in_full_cardinality infinite G rayless
      (fun _ : Unit => T) (fun _ => plenty)
    exact ⟨S ∩ T,fun _ h => h.2,ind.mono (fun _ h => h.1),hit ()⟩
  obtain ⟨A',subA,ia,ca⟩ := one A (#A) inf le_rfl
  obtain ⟨B',subB,ib,cb⟩ := one B κ (inf.trans (gap.le.trans (Ordinal.cof_ord_le κ))) large
  obtain ⟨F,cover⟩ := finite_edge_lists_of_rayless G rayless
  obtain ⟨C,D,sc,sd,cc,cd,apart⟩ := cross_free_rows_of_cofinality_gap A' B' κ (inf.trans ca)
    ((Cardinal.mk_le_mk_of_subset subA).trans_lt gap) cb F
  refine ⟨C ∪ D,(isIndepSet_iff G).mpr ?_,(ca.trans cc).trans (Cardinal.mk_le_mk_of_subset ?_),
    cd.trans (Cardinal.mk_le_mk_of_subset ?_)⟩
  · intro x hx y hy ne edge
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact (isIndepSet_iff G).mp ia (sc hx) (sc hy) ne edge
    · exact (cover x y edge).elim (apart x hx y hy).2.1 (apart x hx y hy).2.2
    · exact (cover y x edge.symm).elim (apart y hy x hx).2.1 (apart y hy x hx).2.2
    · exact (isIndepSet_iff G).mp ib (sd hx) (sd hy) ne edge
  · exact fun _ h => ⟨Or.inl h,subA (sc h)⟩
  · exact fun _ h => ⟨Or.inr h,subB (sd h)⟩

end OrdinalRay


end SourceSeparatedRaylessReservoirs

#print axioms OrdinalRay.cross_free_rows_of_cofinality_gap
#print axioms OrdinalRay.finite_edge_lists_of_rayless
#print axioms OrdinalRay.independent_mixed_pair_of_cofinality_gap
#eval Lean.versionString
