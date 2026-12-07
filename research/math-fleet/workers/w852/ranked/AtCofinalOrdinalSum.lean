import CofinalOrdinalSum
import NatLexCofinalSum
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

/-- A well-order stratified by natural numbers into small levels has the
registered ray partition when its whole carrier reaches the infinite bound. -/
theorem at_well_order_with_small_natural_strata {X : Type u} (r : X → X → Prop)
    [IsWellOrder X r] (κ : Cardinal.{u}) (inf : ℵ₀ ≤ κ) (size : κ ≤ #X)
    (layer : X → ℕ) (ordered : ∀ x y, r x y → layer x ≤ layer y)
    (rows : ∀ n, #({x : X | layer x = n} : Set X) < κ) :
    Erdos601.HasPathOrIndepSetOfType (Ordinal.type r) := by
  rw [type_eq_initial_of_natural_strata r κ inf size layer ordered rows]
  exact at_initial_ordinal κ inf

/-- The ray partition relation for the concrete countable lexicographic sum of
arbitrary well-orders with cardinalities cofinal below κ. -/
theorem at_nat_lex_sum_of_cofinal_cardinals {X : ℕ → Type u} (r : ∀ n, X n → X n → Prop)
    [∀ n, IsWellOrder (X n) (r n)] (κ : Cardinal.{u}) (inf : ℵ₀ ≤ κ)
    (below : ∀ n, #(X n) < κ) (cofinal : ∀ c < κ, ∃ n, c < #(X n)) :
    Erdos601.HasPathOrIndepSetOfType
      (@Ordinal.type (Σ n, X n) (Sigma.Lex (· < ·) r) (nat_sigma_lex_well_order r)) := by
  rw [nat_lex_sum_type_of_cofinal_cardinals r κ inf below cofinal]
  exact at_initial_ordinal κ inf

end OrdinalRay

#print axioms OrdinalRay.at_countable_sum_of_cofinal_cardinals
#print axioms OrdinalRay.at_well_order_with_small_natural_strata
#print axioms OrdinalRay.at_nat_lex_sum_of_cofinal_cardinals
