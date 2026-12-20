import CardinalForestUniversality

/-! # Embedding smaller forests outside a forbidden set -/

namespace OrdinalRay

open Cardinal Ordinal Set SimpleGraph
open scoped Cardinal

/-- All forests of size strictly below an uncountable principal carrier
embed off any smaller forbidden set, even when the carrier cardinal is
singular. Distinct components may have arbitrarily large finite heights. -/
theorem principal_contains_forest_below_carrier {X V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (η : Ordinal.{0}) (size : typeLT V = ω ^ η)
    (uncountable : ℵ₀ < (ω ^ η).card) (absent : ω ^ η ∉ independentSpectrum G)
    (small : #X < (ω ^ η).card) (parent : X → Option X) (level remaining : X → ℕ)
    (lower : ∀ x p, parent x = some p → level p < level x)
    (height : ∀ x p, parent x = some p → remaining p = remaining x + 1)
    (D : Set V) (forbid : #D < (ω ^ η).card) :
    ∃ f : X → V, Function.Injective f ∧ (∀ x, f x ∉ D) ∧
      ∀ x p, parent x = some p → G.Adj (f p) (f x) := by
  let μ := max ℵ₀ (max #X #D)
  have inf : ℵ₀ ≤ μ := le_max_left _ _
  have leX : #X ≤ μ := (le_max_left _ _).trans (le_max_right _ _)
  have leD : #D ≤ μ := (le_max_right _ _).trans (le_max_right _ _)
  have smallμ : μ < (ω ^ η).card := max_lt uncountable (max_lt small forbid)
  exact principal_contains_forests_at_all_regular_cardinals (Cardinal.isRegular_succ inf)
    (leX.trans (Order.le_succ μ)) G rayless η (Order.succ_le_iff.mpr smallμ) size absent
    parent level remaining lower height D (leD.trans_lt (Order.lt_succ μ))

end OrdinalRay

#print axioms OrdinalRay.principal_contains_forest_below_carrier
