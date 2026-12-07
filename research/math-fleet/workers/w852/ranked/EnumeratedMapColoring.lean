prelude
import IndexedMapColoring

/-! Countably indexed directed maps as a specialization of arbitrary indexed coloring. -/

namespace OrdinalRay

universe u v

/-- Apply a finite word of natural-number edge indices, with the leading index last. -/
def followIndices {V : Type u} (step : V → Nat → Option V) (i : V) (word : List Nat) : Option V :=
  followWord step i word

/-- A proper coloring for countably enumerated directed graphs on a well-order. -/
theorem color_enumerated_map {V : Type u} {C : Type v}
    (r : V → V → Prop) (wf : WellFounded r)
    (trich : ∀ x y, r x y ∨ x = y ∨ r y x)
    (minimum : ∀ P : V → Prop, (∃ x, P x) → ∃ x, P x ∧ ∀ y, P y → ¬ r y x)
    (step : V → Nat → Option V) (base : C)
    (avoid : ∀ g : Nat → C, ∃ c : C, ∀ n, c ≠ g n) :
    ∃ color : V → C × List Nat, ∀ x y, x ≠ y → (∃ n, step x n = some y) →
      color x ≠ color y :=
  color_indexed_map r wf trich minimum step base avoid

end OrdinalRay

#print axioms OrdinalRay.color_enumerated_map
