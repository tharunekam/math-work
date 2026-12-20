import SmallNeighborhoods
import SingularCardinalLayers

namespace OrdinalRay

open Cardinal Set SimpleGraph
open scoped Cardinal

/-- When fewer than κ cardinal bounds are cofinal below κ, small unions
of neighborhoods force a single bound for all vertex degrees. -/
theorem uniform_degree_of_small_cofinal_family {I V : Type} {κ : Cardinal.{0}}
    (width : #I < κ) (d : I → Cardinal.{0}) (small : ∀ i, d i < κ)
    (cofinal : ∀ μ < κ, ∃ i, μ ≤ d i) (G : SimpleGraph V) (closed : SmallNeighborhoodUnions κ G) :
    ∃ μ < κ, ∀ x, #(G.neighborSet x) ≤ μ := by
  classical
  by_contra! h
  choose v hv using fun i => h (d i) (small i)
  let A := Set.range v
  let U := ⋃ x : A, G.neighborSet x.val
  have tiny : #U < κ := closed A (Cardinal.mk_range_le.trans_lt width)
  obtain ⟨i, le⟩ := cofinal #U tiny
  have sub : G.neighborSet (v i) ⊆ U := by
    intro y edge
    exact Set.mem_iUnion.mpr ⟨⟨v i,i,rfl⟩,edge⟩
  exact (hv i).not_ge ((Cardinal.mk_le_mk_of_subset sub).trans le)

/-- At a singular cardinal the union condition is equivalent to a
uniform bound strictly below κ on all vertex degrees. -/
theorem smallNeighborhoodUnions_iff_singular_uniform {V : Type} {κ : Cardinal.{0}}
    (singular : κ.IsSingular) (G : SimpleGraph V) :
    SmallNeighborhoodUnions κ G ↔ ∃ μ < κ, ∀ x, #(G.neighborSet x) ≤ μ := by
  obtain ⟨d, small, cofinal⟩ := cofinal_cardinal_layers κ
  have width : #κ.ord.cof.ord.ToType < κ := by simpa using singular.cof_ord_lt
  exact ⟨uniform_degree_of_small_cofinal_family width d small cofinal G,
    fun ⟨_, less, bounded⟩ => smallNeighborhoodUnions_of_uniform singular.aleph0_le less G bounded⟩

end OrdinalRay

#print axioms OrdinalRay.uniform_degree_of_small_cofinal_family
#print axioms OrdinalRay.smallNeighborhoodUnions_iff_singular_uniform
