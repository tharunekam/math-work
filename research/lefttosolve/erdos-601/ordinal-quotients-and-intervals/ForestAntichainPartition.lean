import ForestOrderStructure
import DominatingCliquePartition
import Mathlib.Order.Antichain

/-! # Antichain partitions in finite-ancestor forests -/

namespace OrdinalRay

open Erdos601 Ordinal Set SimpleGraph

/-- The independent sets of the forest comparability graph are exactly
the antichains of the forest order. -/
theorem FiniteAncestorOrder.indep_iff_antichain {V : Type} (t : FiniteAncestorOrder V) (S : Set V) :
    t.graph.IsIndepSet S ↔ IsAntichain t.le S := by
  constructor
  · intro h x hx y hy ne xy
    exact (isIndepSet_iff _).mp h hx hy ne ⟨ne,Or.inl xy⟩
  · intro h
    apply (isIndepSet_iff _).mpr
    intro x hx y hy ne e
    exact e.2.elim (h hx hy ne) (h hy hx ne.symm)

/-- A graph-free formulation on a fixed well-order. The forest order
is independent of the ambient well-order used to measure the antichain. -/
theorem ordinal_ray_partition_iff_forest_antichain {V : Type} [LinearOrder V] [WellFoundedLT V]
    (β : Ordinal.{0}) :
    (∀ G : SimpleGraph V, HasRay G ∨ β ∈ independentSpectrum G) ↔
    ∀ t : FiniteAncestorOrder V, t.hasInfiniteChain ∨
      ∃ S : Set V, IsAntichain t.le S ∧ typeLT S = β := by
  classical
  constructor
  · intro good t
    rcases good t.graph with ray | ⟨S,indep,eq⟩
    · exact Or.inl (t.ray_iff_chain.mp ray)
    · exact Or.inr ⟨S,(t.indep_iff_antichain S).mp indep,eq⟩
  · intro good G
    by_cases ray : HasRay G
    · exact Or.inl ray
    · obtain ⟨H,inc,no,dom⟩ := rayless_dominating_completion G ray
      obtain ⟨t,eq⟩ := forest_order_of_dominated_rayless H dom no
      rcases good t with chain | ⟨S,antichain,order⟩
      · exact (no (eq ▸ t.ray_iff_chain.mpr chain)).elim
      · have independent := (t.indep_iff_antichain S).mpr antichain
        rw [eq] at independent
        refine Or.inr ⟨S,(isIndepSet_iff _).mpr ?_,order⟩
        intro x hx y hy distinct edge
        exact (isIndepSet_iff _).mp independent hx hy distinct (inc edge)

/-- Erdős 601 becomes a question only about antichains of finite-ancestor
forest orders whose chains are finite. It holds for any ordinal carrier. -/
theorem erdos601_iff_forest_antichain (α : Ordinal.{0}) :
    HasPathOrIndepSetOfType α ↔ ∀ t : FiniteAncestorOrder α.ToType,
      ¬ t.hasInfiniteChain → ∃ S : Set α.ToType, IsAntichain t.le S ∧ typeLT S = α := by
  classical
  change (∀ G : SimpleGraph α.ToType, HasRay G ∨ α ∈ independentSpectrum G) ↔ _
  rw [ordinal_ray_partition_iff_forest_antichain]
  constructor
  · intro h t no
    exact (h t).resolve_left no
  · intro h t
    by_cases chain : t.hasInfiniteChain
    · exact Or.inl chain
    · exact Or.inr (h t chain)

end OrdinalRay

#print axioms OrdinalRay.FiniteAncestorOrder.indep_iff_antichain
#print axioms OrdinalRay.ordinal_ray_partition_iff_forest_antichain
#print axioms OrdinalRay.erdos601_iff_forest_antichain
