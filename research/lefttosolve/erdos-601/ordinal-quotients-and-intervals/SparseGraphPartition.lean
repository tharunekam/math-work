import LocalizedObstructions

/-! # Independent subsets of sparse ordinal graphs -/

namespace OrdinalRay

open Cardinal Ordinal Erdos601 SimpleGraph Set
open scoped Cardinal

/-- All endpoints of all edges of G lie in a set of size below κ. -/
def SmallEdgeSupport {V : Type} (κ : Cardinal.{0}) (G : SimpleGraph V) : Prop :=
  ∃ B : Set V, #B < κ ∧ ∀ x y, G.Adj x y → x ∈ B ∧ y ∈ B

theorem uniform_degree_of_small_edge_support {V : Type} {κ : Cardinal.{0}} (G : SimpleGraph V)
    (small : SmallEdgeSupport κ G) : ∃ μ < κ, ∀ x, #(G.neighborSet x) ≤ μ := by
  obtain ⟨B, bound, cover⟩ := small
  exact ⟨#B, bound, fun x => Cardinal.mk_le_mk_of_subset (fun y edge => (cover x y edge).2)⟩

/-- Testing only graphs with small edge support already detects all
failures for the original union-of-neighborhoods restriction. -/
theorem small_support_partition_iff_remainder {κ : Cardinal.{0}} (infinite : ℵ₀ ≤ κ) (α : Ordinal.{0}) :
    (∀ G : SimpleGraph α.ToType, SmallEdgeSupport κ G → HasRay G ∨ α ∈ independentSpectrum G) ↔
      HasPathOrIndepSetOfType (α % κ.ord) := by
  constructor
  · intro tests
    by_contra neg
    have bad := (small_neighborhood_partition_iff_remainder infinite α).not.mpr neg
    obtain ⟨G,B,_,typeB,edges,noRay,noCopy⟩ := localized_counterexample_of_small_neighborhood_failure infinite α bad
    have short : #B < κ := by
      have eq := congrArg Ordinal.card typeB
      simpa only [Ordinal.card_type] using eq.trans_lt
        (Cardinal.lt_ord.mp (Ordinal.mod_lt α (Cardinal.isSuccLimit_ord infinite).ne_zero))
    exact (tests G ⟨B,short,edges⟩).elim noRay noCopy
  · intro good G support
    obtain ⟨μ,small,bounded⟩ := uniform_degree_of_small_edge_support G support
    exact (small_neighborhood_partition_iff_remainder infinite α).mpr good G
      (smallNeighborhoodUnions_of_uniform infinite small G bounded)

/-- Uniform bounds below κ give exactly the same partition relation for
all infinite κ, even at regular κ where the graph classes can differ. -/
theorem uniform_degree_partition_iff_remainder {κ : Cardinal.{0}} (infinite : ℵ₀ ≤ κ) (α : Ordinal.{0}) :
    (∀ G : SimpleGraph α.ToType, (∃ μ < κ, ∀ x, #(G.neighborSet x) ≤ μ) →
      HasRay G ∨ α ∈ independentSpectrum G) ↔ HasPathOrIndepSetOfType (α % κ.ord) := by
  constructor
  · intro test
    exact (small_support_partition_iff_remainder infinite α).mp
      (fun G support => test G (uniform_degree_of_small_edge_support G support))
  · rintro good G ⟨μ,small,bounded⟩
    exact (small_neighborhood_partition_iff_remainder infinite α).mpr good G
      (smallNeighborhoodUnions_of_uniform infinite small G bounded)

/-- Increasing the cardinal threshold only enlarges the graph family
that must pass, so the positive remainders form a downward closed set
among infinite cardinals. -/
theorem remainder_positive_antitone {κ ν : Cardinal.{0}} (infinite : ℵ₀ ≤ κ) (le : κ ≤ ν)
    (α : Ordinal.{0}) (good : HasPathOrIndepSetOfType (α % ν.ord)) :
    HasPathOrIndepSetOfType (α % κ.ord) := by
  apply (uniform_degree_partition_iff_remainder infinite α).mp
  rintro G ⟨μ,small,bounded⟩
  exact (uniform_degree_partition_iff_remainder (infinite.trans le) α).mpr good G
    ⟨μ,small.trans_le le,bounded⟩

end OrdinalRay

#print axioms OrdinalRay.SmallEdgeSupport
#print axioms OrdinalRay.uniform_degree_of_small_edge_support
#print axioms OrdinalRay.small_support_partition_iff_remainder
#print axioms OrdinalRay.uniform_degree_partition_iff_remainder
#print axioms OrdinalRay.remainder_positive_antitone
