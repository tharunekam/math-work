import FiniteAncestorRepresentation
import Mathlib.Order.Preorder.Finite

namespace OrdinalRay

open Set SimpleGraph

/-- In every nonempty connected set in a forest comparability graph,
one member is an ancestor of every member. -/
theorem FiniteAncestorOrder.connected_has_common_ancestor {V : Type} (t : FiniteAncestorOrder V)
    (A : Set V) (ne : A.Nonempty) (cuts : ConnectedCutsOn t.graph A) :
    ∃ r ∈ A, ∀ x ∈ A, t.le x r := by
  classical
  let : PartialOrder V := t.toPartialOrder
  obtain ⟨v,hv⟩ := ne
  let U := {y : V | t.le v y} ∩ A
  have finite : U.Finite := (t.upper_finite v).subset Set.inter_subset_left
  obtain ⟨r,hr,maximal⟩ := finite.exists_maximal ⟨v,t.le_refl v,hv⟩
  have top {y : V} (hy : y ∈ A) (ry : t.le r y) : t.le y r :=
    maximal ⟨t.le_trans _ _ _ hr.1 ry,hy⟩ ry
  let B := {x : V | t.le x r}
  refine ⟨r,hr.2,fun x hx => ?_⟩
  apply (show A ⊆ B from connected_region_subset_of_closed t.graph cuts ⟨r,hr.2,t.le_refl r⟩ ?_) hx
  intro x hx y hy e
  rcases e.2 with xy | yx
  · rcases t.upper_chain x y r xy hx.2 with yr | ry
    · exact yr
    · exact top hy ry
  · exact t.le_trans _ _ _ yx hx.2

theorem FiniteAncestorOrder.dominated {V : Type} (t : FiniteAncestorOrder V) :
    DominatedRegionsOn t.graph Set.univ := by
  intro A _ ne cuts
  obtain ⟨r,hr,above⟩ := t.connected_has_common_ancestor A ne cuts
  exact ⟨r,hr,fun x hx diff => ⟨diff.symm,Or.inr (above x hx)⟩⟩

/-- A chain expressed by its distinct vertices in an infinite sequence. -/
def FiniteAncestorOrder.hasInfiniteChain {V : Type} (t : FiniteAncestorOrder V) : Prop :=
  ∃ f : ℕ → V, Function.Injective f ∧ ∀ i j, i < j → t.le (f i) (f j) ∨ t.le (f j) (f i)

/-- The obstruction for a forest order is entirely order theoretic. -/
theorem FiniteAncestorOrder.ray_iff_chain {V : Type} (t : FiniteAncestorOrder V) :
    HasRay t.graph ↔ t.hasInfiniteChain := by
  rw [ray_iff_infinite_clique_of_dominated t.graph t.dominated]
  constructor
  · rintro ⟨f,inj,all⟩
    exact ⟨f,inj,fun i j h => (all i j h).2⟩
  · rintro ⟨f,inj,all⟩
    exact ⟨f,inj,fun i j h => ⟨inj.ne h.ne,all i j h⟩⟩

end OrdinalRay

#print axioms OrdinalRay.FiniteAncestorOrder.connected_has_common_ancestor
#print axioms OrdinalRay.FiniteAncestorOrder.dominated
#print axioms OrdinalRay.FiniteAncestorOrder.ray_iff_chain
