import CardinalPositiveTail
import IsolatedPrefixSpectrum
import RayMapEmbedding

/-! # Partition relations with small neighborhood unions -/

namespace OrdinalRay

open Cardinal Ordinal Erdos601 Set SimpleGraph
open scoped Cardinal

/-- The partition relation for graphs in which every set of fewer than κ
vertices has fewer than κ neighbors in total. -/
def SmallNeighborhoodPartition (κ : Cardinal.{0}) (α : Ordinal.{0}) : Prop :=
  ∀ G : SimpleGraph α.ToType, SmallNeighborhoodUnions κ G →
    HasRay G ∨ α ∈ independentSpectrum G

theorem small_neighborhood_partition_on_model {X : Type} [LinearOrder X] [WellFoundedLT X]
    {κ : Cardinal.{0}} {α : Ordinal.{0}} (size : typeLT X = α) (good : SmallNeighborhoodPartition κ α)
    (G : SimpleGraph X) (closed : SmallNeighborhoodUnions κ G) :
    HasRay G ∨ α ∈ independentSpectrum G := by
  obtain ⟨e⟩ := OMA.Erdos601EHM.exists_orderIso_toType size
  rcases good (G.comap e.symm) (smallNeighborhoodUnions_comap G closed e.symm e.symm.injective) with ray | free
  · obtain ⟨f, inj, edges⟩ := ray
    exact Or.inl ⟨e.symm ∘ f, e.symm.injective.comp inj, edges⟩
  · exact Or.inr (spectrum_comap_subset G e.symm e.symm.strictMono free)

/-- A universal assertion for the restricted graphs on a+b implies the
unrestricted assertion on the last block, if that block has cardinality below κ. -/
theorem positive_small_tail_of_small_neighborhood_sum (a b : Ordinal.{0}) {κ : Cardinal.{0}}
    (small : b.card < κ) (good : SmallNeighborhoodPartition κ (a+b)) : HasPathOrIndepSetOfType b := by
  intro G
  let X := a.ToType ⊕ₗ b.ToType
  let r : b.ToType ↪ X := ⟨fun y => toLex (Sum.inr y), fun _ _ h => Sum.inr.inj h⟩
  have size : typeLT X = a+b := by
    rw [OMA.Erdos601EHM.typeLT_sumLex, Ordinal.type_toType, Ordinal.type_toType]
  have tiny : #b.ToType < κ := by simpa only [Cardinal.mk_toType] using small
  have closed : SmallNeighborhoodUnions κ (isolatedPrefixGraph a.ToType G) :=
    smallNeighborhoodUnions_map_from_small tiny G r
  rcases small_neighborhood_partition_on_model size good _ closed with ray | full
  · exact Or.inl ((hasRay_map_embedding_iff G r).mp ray)
  · right
    have copy : typeLT X ∈ independentSpectrum (isolatedPrefixGraph a.ToType G) := by rwa [size]
    obtain ⟨S, free, eq⟩ := (isolated_prefix_full_iff (X := a.ToType) G).mp copy
    exact ⟨S,free,eq.trans (Ordinal.type_toType b)⟩

/-- For every infinite cardinal, including singular cardinals, the
restricted partition relation on any ordinal is exactly the unrestricted
relation on its remainder modulo the initial ordinal of that cardinal. -/
theorem small_neighborhood_partition_iff_remainder {κ : Cardinal.{0}} (infinite : ℵ₀ ≤ κ)
    (α : Ordinal.{0}) : SmallNeighborhoodPartition κ α ↔ HasPathOrIndepSetOfType (α % κ.ord) := by
  constructor
  · intro good
    have pos : 0 < κ.ord := Ordinal.omega0_pos.trans_le (by simpa only [← Cardinal.ord_aleph0] using Cardinal.ord_le_ord.mpr infinite)
    apply positive_small_tail_of_small_neighborhood_sum (κ.ord * (α / κ.ord)) _ (Cardinal.lt_ord.mp (Ordinal.mod_lt _ pos.ne'))
    simpa only [Ordinal.div_add_mod] using good
  · exact fun tail G closed => small_neighborhood_partition_of_remainder infinite α tail G closed

/-- When κ is regular, pointwise strict degree bounds suffice and give
the same necessary and sufficient condition. -/
theorem regular_degree_partition_iff_remainder {κ : Cardinal.{0}} (reg : κ.IsRegular)
    (α : Ordinal.{0}) :
    (∀ G : SimpleGraph α.ToType, (∀ x, #(G.neighborSet x) < κ) →
      HasRay G ∨ α ∈ independentSpectrum G) ↔ HasPathOrIndepSetOfType (α % κ.ord) := by
  rw [← small_neighborhood_partition_iff_remainder reg.aleph0_le]
  exact ⟨fun h G closed => h G ((smallNeighborhoodUnions_iff_regular_degree reg G).mp closed),
    fun h G degree => h G ((smallNeighborhoodUnions_iff_regular_degree reg G).mpr degree)⟩

end OrdinalRay

#print axioms OrdinalRay.SmallNeighborhoodPartition
#print axioms OrdinalRay.small_neighborhood_partition_on_model
#print axioms OrdinalRay.positive_small_tail_of_small_neighborhood_sum
#print axioms OrdinalRay.small_neighborhood_partition_iff_remainder
#print axioms OrdinalRay.regular_degree_partition_iff_remainder
