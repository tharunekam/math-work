import DominatingRayCliques
import IndependentSpectrum

/-! The dominating-clique characterization of the ordinal ray partition relation. -/

namespace OrdinalRay

open Erdos601 Ordinal SimpleGraph Set

/-- On any given well-order and for any target type, the unrestricted
ray-versus-independent-set question is exactly a clique-versus-independent-set
question on graphs with a dominating vertex in each connected region. -/
theorem ordinal_ray_partition_iff_dominating_clique {V : Type} [LinearOrder V] [WellFoundedLT V]
    (β : Ordinal.{0}) :
    (∀ G : SimpleGraph V, HasRay G ∨ β ∈ independentSpectrum G) ↔
    ∀ H : SimpleGraph V, DominatedRegionsOn H Set.univ →
      HasInfiniteClique H ∨ β ∈ independentSpectrum H := by
  classical
  constructor
  · intro good H dom
    exact (good H).imp ((ray_iff_infinite_clique_of_dominated H dom).mp) id
  · intro good G
    by_cases ray : HasRay G
    · exact Or.inl ray
    · obtain ⟨H,inc,no,dom⟩ := rayless_dominating_completion G ray
      rcases good H dom with clique | ⟨S,indep,eq⟩
      · exact (no ((ray_iff_infinite_clique_of_dominated H dom).mpr clique)).elim
      · refine Or.inr ⟨S,(isIndepSet_iff G).mpr ?_,eq⟩
        intro x hx y hy distinct edge
        exact (isIndepSet_iff H).mp indep hx hy distinct (inc edge)

/-- The original Erdős predicate restricted to the registered carrier,
with the ray replaced by an infinite clique. -/
theorem erdos601_iff_dominating_clique_partition (α : Ordinal.{0}) :
    HasPathOrIndepSetOfType α ↔ ∀ H : SimpleGraph α.ToType, DominatedRegionsOn H Set.univ →
      HasInfiniteClique H ∨ α ∈ independentSpectrum H :=
  ordinal_ray_partition_iff_dominating_clique α

end OrdinalRay

#print axioms OrdinalRay.ordinal_ray_partition_iff_dominating_clique
#print axioms OrdinalRay.erdos601_iff_dominating_clique_partition
