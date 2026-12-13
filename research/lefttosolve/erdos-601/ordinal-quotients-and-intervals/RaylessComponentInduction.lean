import RaylessColorComponents
import Ray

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
