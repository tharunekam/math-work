prelude
import IndexedMapColoring

/-! Convert local embeddings of arbitrary successor sets into a single indexed
presentation and color the resulting relation on its original vertex set. -/

namespace OrdinalRay

universe u v w

/-- A family of injections from outgoing neighbors to J enumerates exactly the edges.
The empty successor set and an empty index type are permitted. -/
theorem enumerate_injected_successors {V : Type u} {J : Type w}
    (edge : V → V → Prop) (index : ∀ x, {y : V // edge x y} → J)
    (injective : ∀ x a b, index x a = index x b → a = b) :
    ∃ step : V → J → Option V, ∀ x y, edge x y ↔ ∃ j, step x j = some y := by
  letI : (p : Prop) → Decidable p := Classical.propDecidable
  let S (x : V) := {y : V // edge x y}
  let step (x : V) (j : J) : Option V :=
    if h : ∃ a : S x, index x a = j then some (Classical.choose h).val else none
  refine ⟨step, ?_⟩
  intro x y
  constructor
  · intro hy
    let a : S x := ⟨y, hy⟩
    have h : ∃ b : S x, index x b = index x a := ⟨a, rfl⟩
    refine ⟨index x a, ?_⟩
    dsimp only [step]
    rw [dif_pos h]
    exact congrArg some (congrArg Subtype.val (injective x _ a (Classical.choose_spec h)))
  · intro witness
    cases witness with
    | intro j eq =>
      cases Classical.em (∃ a : S x, index x a = j) with
      | inl h =>
        dsimp only [step] at eq
        rw [dif_pos h] at eq
        exact (Option.some.inj eq) ▸ (Classical.choose h).property
      | inr h =>
        dsimp only [step] at eq
        rw [dif_neg h] at eq
        cases eq

/-- A proper coloring uses only local bounds on the sizes of successor sets. -/
theorem color_locally_injected_map {V : Type u} {C : Type v} {J : Type w}
    (r : V → V → Prop) (wf : WellFounded r)
    (trich : ∀ x y, r x y ∨ x = y ∨ r y x)
    (minimum : ∀ P : V → Prop, (∃ x, P x) → ∃ x, P x ∧ ∀ y, P y → ¬ r y x)
    (edge : V → V → Prop) (index : ∀ x, {y : V // edge x y} → J)
    (injective : ∀ x a b, index x a = index x b → a = b)
    (base : C) (avoid : ∀ g : J → C, ∃ c, ∀ j, c ≠ g j) :
    ∃ color : V → C × List J, ∀ x y, x ≠ y → edge x y → color x ≠ color y := by
  cases enumerate_injected_successors edge index injective with
  | intro step presents =>
    cases color_indexed_map r wf trich minimum step base avoid with
    | intro color proper =>
      exact ⟨color, fun x y ne h => proper x y ne ((presents x y).mp h)⟩

/-- Choose a large free class when every coloring into the constructed palette
has a large fiber. Largeness may be cardinality, or any predicate with this property. -/
theorem free_class_of_local_injections {V : Type u} {C : Type v} {J : Type w}
    (r : V → V → Prop) (wf : WellFounded r)
    (trich : ∀ x y, r x y ∨ x = y ∨ r y x)
    (minimum : ∀ P : V → Prop, (∃ x, P x) → ∃ x, P x ∧ ∀ y, P y → ¬ r y x)
    (edge : V → V → Prop) (index : ∀ x, {y : V // edge x y} → J)
    (injective : ∀ x a b, index x a = index x b → a = b)
    (base : C) (avoid : ∀ g : J → C, ∃ c, ∀ j, c ≠ g j)
    (large : (V → Prop) → Prop)
    (pigeonhole : ∀ f : V → C × List J, ∃ c, large (fun x => f x = c)) :
    ∃ A : V → Prop, large A ∧ ∀ x y, A x → A y → x ≠ y → ¬ edge x y := by
  cases color_locally_injected_map r wf trich minimum edge index injective base avoid with
  | intro color proper =>
    cases pigeonhole color with
    | intro c hc =>
      exact ⟨fun x => color x = c, hc, fun x y hx hy ne h => proper x y ne h (hx.trans hy.symm)⟩

end OrdinalRay

#print axioms OrdinalRay.enumerate_injected_successors
#print axioms OrdinalRay.color_locally_injected_map
#print axioms OrdinalRay.free_class_of_local_injections
