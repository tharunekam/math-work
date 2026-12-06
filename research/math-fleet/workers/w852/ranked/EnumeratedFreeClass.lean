prelude
import EnumeratedMapColoring

/-! A concrete palette for countably enumerated graphs and independent color classes. -/

namespace OrdinalRay

universe u v

/-- Existence of minimal elements for all nonempty predicates implies well-foundedness. -/
theorem wellFounded_of_predicate_minimum {V : Type u} (r : V → V → Prop)
    (minimum : ∀ P : V → Prop, (∃ x, P x) → ∃ x, P x ∧ ∀ y, P y → ¬ r y x) :
    WellFounded r := by
  refine WellFounded.intro (fun x => Classical.byContradiction (fun hx => ?_))
  have bad : ∃ y : V, ¬ Acc r y := ⟨x, hx⟩
  cases minimum (fun y => ¬ Acc r y) bad with
  | intro m hm =>
    exact hm.left (Acc.intro m (fun y hy => Classical.byContradiction (fun h => hm.right y h hy)))

/-- The Boolean sequences escape every countable list by a diagonal choice. -/
theorem boolean_sequences_escape (g : Nat → Nat → Bool) :
    ∃ c : Nat → Bool, ∀ n, c ≠ g n := by
  refine ⟨fun n => !(g n n), ?_⟩
  intro n eq
  have point := congrFun eq n
  change (!(g n n)) = g n n at point
  cases h : g n n <;> simp [h] at point

/-- Every countably enumerated directed relation on a well-order can be colored
by Boolean sequences and finite natural-number words. Each color class is free
of directed edges between distinct vertices. -/
theorem boolean_coloring_of_countable_edges {V : Type u}
    (r : V → V → Prop) (trich : ∀ x y, r x y ∨ x = y ∨ r y x)
    (minimum : ∀ P : V → Prop, (∃ x, P x) → ∃ x, P x ∧ ∀ y, P y → ¬ r y x)
    (step : V → Nat → Option V) :
    ∃ color : V → (Nat → Bool) × List Nat, ∀ x y, x ≠ y →
      (∃ n, step x n = some y) → color x ≠ color y :=
  color_enumerated_map r (wellFounded_of_predicate_minimum r minimum) trich minimum step
    (fun _ => false) boolean_sequences_escape

/-- Given a size notion with a pigeonhole principle for the constructed palette,
there exists a large free class. This also applies to singular sizes whenever
the stated pigeonhole hypothesis holds. -/
theorem large_free_class_of_enumerated_map {V : Type u} {C : Type v}
    (r : V → V → Prop) (trich : ∀ x y, r x y ∨ x = y ∨ r y x)
    (minimum : ∀ P : V → Prop, (∃ x, P x) → ∃ x, P x ∧ ∀ y, P y → ¬ r y x)
    (step : V → Nat → Option V) (base : C)
    (avoid : ∀ g : Nat → C, ∃ c : C, ∀ n, c ≠ g n)
    (large : (V → Prop) → Prop)
    (pigeonhole : ∀ color : V → C × List Nat, ∃ c, large (fun x => color x = c)) :
    ∃ A : V → Prop, large A ∧ ∀ x y, A x → A y → x ≠ y →
      ∀ n, step x n ≠ some y := by
  cases color_enumerated_map r (wellFounded_of_predicate_minimum r minimum) trich minimum step
      base avoid with
  | intro color proper =>
    cases pigeonhole color with
    | intro c size =>
      refine ⟨fun x => color x = c, size, ?_⟩
      intro x y hx hy ne n edge
      exact proper x y ne ⟨n, edge⟩ (hx.trans hy.symm)

end OrdinalRay

#print axioms OrdinalRay.wellFounded_of_predicate_minimum
#print axioms OrdinalRay.boolean_sequences_escape
#print axioms OrdinalRay.boolean_coloring_of_countable_edges
#print axioms OrdinalRay.large_free_class_of_enumerated_map
