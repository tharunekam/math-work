import CountableRowStars
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

namespace OrdinalRay

open Cardinal Ordinal Set
open scoped Cardinal

/-- The successor bound for pairwise interacting rows is attained by a star forest.
The address type has cardinal κ and each row consists of those addresses and a center. -/
theorem successor_rows_complete_interactions (κ : Cardinal.{0}) :
    ∃ G : SimpleGraph ((Order.succ κ).ord.ToType ×ₗ Option κ.ord.ToType), ¬ HasRay G ∧
      ∀ i j : (Order.succ κ).ord.ToType, i ≠ j → ∃ x y : Option κ.ord.ToType,
        G.Adj (toLex (i,x)) (toLex (j,y)) := by
  apply complete_interactions_of_predecessor_embeddings
  intro i
  have size : #((Order.succ κ).ord.ToType) = Order.succ κ := by simp
  have lt : #(Set.Iio i) < Order.succ κ :=
    (Cardinal.mk_Iio_lt i (by change (#((Order.succ κ).ord.ToType)).ord =
      typeLT (Order.succ κ).ord.ToType; simp)).trans_eq size
  have le : #(Set.Iio i) ≤ #(κ.ord.ToType) := by
    simpa only [Cardinal.mk_toType,Cardinal.card_ord] using (Order.lt_succ_iff.mp lt)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 le
  exact ⟨e,e.injective⟩

theorem infinite_cardinal_star_row_width {κ : Cardinal.{0}} (infinite : ℵ₀ ≤ κ) :
    #(Option κ.ord.ToType) = κ := by
  rw [Cardinal.mk_option]
  simpa using Cardinal.add_one_eq infinite

end OrdinalRay

#print axioms OrdinalRay.successor_rows_complete_interactions
#print axioms OrdinalRay.infinite_cardinal_star_row_width
