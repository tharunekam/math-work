import SparseGraphPartition
import DegreeThresholds

/-! # Continuity of degree thresholds at uncountable cardinals -/

namespace OrdinalRay

open Cardinal Ordinal Erdos601
open scoped Cardinal

/-- At any uncountable threshold, all fixed infinite bounds below it
suffice. At a limit cardinal the successor thresholds appearing on the
right are themselves strictly smaller. -/
theorem remainder_iff_all_smaller_degree_bounds {κ : Cardinal.{0}} (uncountable : ℵ₀ < κ)
    (α : Ordinal.{0}) :
    HasPathOrIndepSetOfType (α % κ.ord) ↔
      ∀ μ : Cardinal.{0}, ℵ₀ ≤ μ → μ < κ → HasPathOrIndepSetOfType (α % (Order.succ μ).ord) := by
  constructor
  · intro good μ infinite less
    exact remainder_positive_antitone (infinite.trans (Order.le_succ μ)) (Order.succ_le_iff.mpr less) α good
  · intro family
    apply (uniform_degree_partition_iff_remainder uncountable.le α).mp
    rintro G ⟨ν,small,bounded⟩
    let μ := max ν ℵ₀
    have infinite : ℵ₀ ≤ μ := le_max_right _ _
    have short : μ < κ := max_lt small uncountable
    exact (bounded_degree_partition_iff_remainder infinite α).mpr (family μ infinite short) G
      (fun x => (bounded x).trans (le_max_left _ _))

/-- Consequently, an uncountable limit cardinal can never be the first
cardinal threshold at which the ordinal remainder fails. -/
theorem smaller_negative_successor_threshold {κ : Cardinal.{0}} (uncountable : ℵ₀ < κ)
    (limit : Order.IsSuccLimit κ) (α : Ordinal.{0}) (bad : ¬ HasPathOrIndepSetOfType (α % κ.ord)) :
    ∃ μ : Cardinal.{0}, ℵ₀ ≤ μ ∧ Order.succ μ < κ ∧
      ¬ HasPathOrIndepSetOfType (α % (Order.succ μ).ord) := by
  have some := (remainder_iff_all_smaller_degree_bounds uncountable α).not.mp bad
  push Not at some
  obtain ⟨μ,infinite,less,neg⟩ := some
  exact ⟨μ,infinite,limit.succ_lt less,neg⟩

/-- The full partition relation at α is equivalent to the collection of
all its tests at fixed infinite maximum degrees. The test at
max(ℵ₀,card α) alone already sees every graph on α. -/
theorem unrestricted_partition_iff_successor_thresholds (α : Ordinal.{0}) :
    HasPathOrIndepSetOfType α ↔ ∀ μ : Cardinal.{0}, ℵ₀ ≤ μ →
      HasPathOrIndepSetOfType (α % (Order.succ μ).ord) := by
  constructor
  · intro good μ infinite
    exact (bounded_degree_partition_iff_remainder infinite α).mp (fun G _ => good G)
  · intro all
    let μ := max α.card ℵ₀
    have small : α < (Order.succ μ).ord := Cardinal.lt_ord.mpr
      ((le_max_left α.card ℵ₀).trans_lt (Order.lt_succ μ))
    simpa only [Ordinal.mod_eq_of_lt small] using all μ (le_max_right _ _)

end OrdinalRay

#print axioms OrdinalRay.remainder_iff_all_smaller_degree_bounds
#print axioms OrdinalRay.smaller_negative_successor_threshold
#print axioms OrdinalRay.unrestricted_partition_iff_successor_thresholds
