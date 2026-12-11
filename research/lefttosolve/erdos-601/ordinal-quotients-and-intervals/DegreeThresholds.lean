import CardinalRemainderClassification
import SingularNeighborhoodUnions
import OrdinalClassificationReduction

/-! # Ordinal quotients at a fixed maximum degree -/

namespace OrdinalRay

open Cardinal Ordinal Erdos601 SimpleGraph
open scoped Cardinal

/-- For each fixed infinite maximum degree μ, the quotient modulus is
the initial ordinal of the successor cardinal of μ. -/
theorem bounded_degree_partition_iff_remainder {μ : Cardinal.{0}} (infinite : ℵ₀ ≤ μ)
    (α : Ordinal.{0}) :
    (∀ G : SimpleGraph α.ToType, (∀ x, #(G.neighborSet x) ≤ μ) →
      HasRay G ∨ α ∈ independentSpectrum G) ↔ HasPathOrIndepSetOfType (α % (Order.succ μ).ord) := by
  simpa only [Order.lt_succ_iff] using regular_degree_partition_iff_remainder (Cardinal.isRegular_succ infinite) α

/-- For singular κ the bound may depend on the graph, provided it is
uniform over the vertices of that graph. -/
theorem singular_uniform_degree_partition_iff_remainder {κ : Cardinal.{0}} (singular : κ.IsSingular)
    (α : Ordinal.{0}) :
    (∀ G : SimpleGraph α.ToType, (∃ μ < κ, ∀ x, #(G.neighborSet x) ≤ μ) →
      HasRay G ∨ α ∈ independentSpectrum G) ↔ HasPathOrIndepSetOfType (α % κ.ord) := by
  rw [← small_neighborhood_partition_iff_remainder singular.aleph0_le]
  exact ⟨fun h G closed => h G ((smallNeighborhoodUnions_iff_singular_uniform singular G).mp closed),
    fun h G bounded => h G ((smallNeighborhoodUnions_iff_singular_uniform singular G).mpr bounded)⟩

/-- Taking a successor commutes with reduction modulo the initial
ordinal of any infinite cardinal. -/
theorem succ_mod_infinite_ord {κ : Cardinal.{0}} (infinite : ℵ₀ ≤ κ) (β : Ordinal.{0}) :
    Order.succ β % κ.ord = Order.succ (β % κ.ord) := by
  have lim := Cardinal.isSuccLimit_ord infinite
  have short := lim.succ_lt (Ordinal.mod_lt β lim.ne_zero)
  calc
    Order.succ β % κ.ord = (κ.ord * (β / κ.ord) + Order.succ (β % κ.ord)) % κ.ord := by
      simp only [Order.succ_eq_add_one, ← add_assoc, Ordinal.div_add_mod]
    _ = Order.succ (β % κ.ord) := (Ordinal.mul_add_mod_self _ _ _).trans (Ordinal.mod_eq_of_lt short)

/-- On successor ordinals the classification has no unknown ordinal
predicate. It is simply divisibility of the predecessor by ord(κ). -/
theorem small_neighborhood_successor_iff_dvd {κ : Cardinal.{0}} (infinite : ℵ₀ ≤ κ) (β : Ordinal.{0}) :
    SmallNeighborhoodPartition κ (Order.succ β) ↔ κ.ord ∣ β := by
  rw [small_neighborhood_partition_iff_remainder infinite, succ_mod_infinite_ord infinite, Ordinal.dvd_iff_mod_eq_zero]
  constructor
  · intro good
    by_contra ne
    exact not_at_nontrivial_successor _ (pos_iff_ne_zero.mpr ne) good
  · intro zero
    simpa [zero] using at_one_ordinal

/-- On β+1 all graphs of maximum degree at most an infinite μ satisfy
the alternative exactly when the initial ordinal of μ⁺ divides β. -/
theorem bounded_degree_successor_iff_dvd {μ : Cardinal.{0}} (infinite : ℵ₀ ≤ μ) (β : Ordinal.{0}) :
    (∀ G : SimpleGraph (Order.succ β).ToType, (∀ x, #(G.neighborSet x) ≤ μ) →
      HasRay G ∨ Order.succ β ∈ independentSpectrum G) ↔ (Order.succ μ).ord ∣ β := by
  rw [bounded_degree_partition_iff_remainder infinite,
    ← small_neighborhood_partition_iff_remainder (infinite.trans (Order.le_succ μ)),
    small_neighborhood_successor_iff_dvd (infinite.trans (Order.le_succ μ))]

end OrdinalRay

#print axioms OrdinalRay.bounded_degree_partition_iff_remainder
#print axioms OrdinalRay.singular_uniform_degree_partition_iff_remainder
#print axioms OrdinalRay.succ_mod_infinite_ord
#print axioms OrdinalRay.small_neighborhood_successor_iff_dvd
#print axioms OrdinalRay.bounded_degree_successor_iff_dvd
