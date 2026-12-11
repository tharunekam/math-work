import CountableRowStars

namespace OrdinalRay

open SimpleGraph Set Cardinal Ordinal
open scoped Cardinal

/-- A rayless star forest on ℵ₁ countable rows, with every pair of rows
interacting. Thus a countable bound on the number of components per row
cannot take the place of a finite bound in the clique-lifting theorem. -/
theorem aleph_one_countable_rows_complete_interactions :
    ∃ G : SimpleGraph ((ℵ₁ : Cardinal.{0}).ord.ToType ×ₗ Option ℕ), ¬ HasRay G ∧
      ∀ i j : (ℵ₁ : Cardinal.{0}).ord.ToType, i ≠ j →
        ∃ x y : Option ℕ, G.Adj (toLex (i,x)) (toLex (j,y)) := by
  apply countable_row_complete_interactions
  intro i
  apply Set.countable_coe_iff.mpr
  apply Cardinal.le_aleph0_iff_set_countable.mp
  apply Cardinal.lt_aleph_one_iff.mp
  have size : #((ℵ₁ : Cardinal.{0}).ord.ToType) = ℵ₁ := by simp
  exact (Cardinal.mk_Iio_lt i (by change (#((ℵ₁ : Cardinal.{0}).ord.ToType)).ord =
    typeLT (ℵ₁ : Cardinal.{0}).ord.ToType; simp)).trans_eq size

end OrdinalRay

#print axioms OrdinalRay.aleph_one_countable_rows_complete_interactions
