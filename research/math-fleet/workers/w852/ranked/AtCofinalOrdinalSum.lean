import CofinalOrdinalSum
import InitialOrdinal

/-! Ray partition at a countable ordinal sum with cofinal block cardinalities. -/

namespace OrdinalRay

open Ordinal Cardinal
open scoped Cardinal

universe u

/-- Every graph on the sum of a sequence of ordinal blocks whose cardinalities
are cofinal below κ has a ray or an independent copy of the whole sum. -/
theorem at_countable_sum_of_cofinal_cardinals (κ : Cardinal.{u}) (inf : ℵ₀ ≤ κ)
    (f : ℕ → Ordinal.{u}) (below : ∀ n, (f n).card < κ)
    (cofinal : ∀ c < κ, ∃ n, c < (f n).card) :
    Erdos601.HasPathOrIndepSetOfType (⨆ n, ordinal_prefix_sum f n) := by
  rw [countable_sum_of_cofinal_cardinals κ inf f below cofinal]
  exact at_initial_ordinal κ inf

end OrdinalRay

#print axioms OrdinalRay.at_countable_sum_of_cofinal_cardinals
