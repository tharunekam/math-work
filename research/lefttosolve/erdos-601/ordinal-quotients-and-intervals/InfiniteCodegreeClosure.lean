import NestedGraphNeighborhoods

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

#print axioms OrdinalRay.infiniteCodegreeClosed_of_dominated
#print axioms OrdinalRay.le_infiniteCodegreeClosure
#print axioms OrdinalRay.infiniteCodegreeClosure_le
#print axioms OrdinalRay.infiniteCodegreeClosure_closed
#print axioms OrdinalRay.infiniteCodegreeClosure_mono
#print axioms OrdinalRay.infiniteCodegreeClosure_idempotent
#print axioms OrdinalRay.hasRay_infiniteCodegreeClosure_iff
#print axioms OrdinalRay.finite_large_neighborhoods
