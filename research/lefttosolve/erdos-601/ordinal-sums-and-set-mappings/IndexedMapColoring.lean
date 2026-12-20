prelude
import WellFoundedColoring

/-! Proper colorings for well-ordered directed graphs with neighbors indexed by
an arbitrary type, including uncountable index sets. -/

namespace OrdinalRay

universe u v w

/-- Apply a finite word of edge labels, with the leading label applied last. -/
def followWord {V : Type u} {J : Type w} (step : V → J → Option V) (i : V) : List J → Option V
  | [] => some i
  | n :: word => match followWord step i word with
    | none => none
    | some x => step x n

/-- Only the labels that actually occur at a vertex need avoid its first color. -/
theorem color_indexed_map_local_palette {V : Type u} {C : Type v} {J : Type w}
    (r : V → V → Prop) (wf : WellFounded r)
    (trich : ∀ x y, r x y ∨ x = y ∨ r y x)
    (minimum : ∀ P : V → Prop, (∃ x, P x) → ∃ x, P x ∧ ∀ y, P y → ¬ r y x)
    (step : V → J → Option V) (base : C)
    (avoid : ∀ x (g : J → C), ∃ c : C, ∀ n, (∃ y, step x n = some y) → c ≠ g n) :
    ∃ color : V → C × List J, ∀ x y, x ≠ y → (∃ n, step x n = some y) →
      color x ≠ color y := by
  let reach (i x : V) := ∃ w, followWord step i w = some x
  have start (x : V) : reach x x := ⟨[], rfl⟩
  let best (x : V) := minimum (fun i => reach i x) ⟨x, start x⟩
  let leader (x : V) := Classical.choose (best x)
  have spec (x : V) : reach (leader x) x ∧ ∀ i, reach i x → ¬ r i (leader x) :=
    Classical.choose_spec (best x)
  let word (x : V) := Classical.choose (spec x).left
  have trace (x : V) : followWord step (leader x) (word x) = some x :=
    Classical.choose_spec (spec x).left
  let rel (y x : V) := r (leader y) (leader x)
  let edge (x y : V) := ∃ n, step x n = some y
  have split (x y : V) (ne : x ≠ y) (e : edge x y) : rel y x ∨ word x ≠ word y := by
    cases e with
    | intro n h =>
      have reaches : reach (leader x) y := by
        refine ⟨n :: word x, ?_⟩
        change (match followWord step (leader x) (word x) with
          | none => none | some z => step z n) = some y
        rw [trace x]
        exact h
      cases trich (leader y) (leader x) with
      | inl lt => exact Or.inl lt
      | inr rest =>
        cases rest with
        | inl same =>
          refine Or.inr (fun equal => ne ?_)
          have hy := trace y
          rw [same, ← equal] at hy
          exact Option.some.inj ((trace x).symm.trans hy)
        | inr gt => exact False.elim ((spec y).right _ reaches gt)
  letI : (p : Prop) → Decidable p := Classical.propDecidable
  let en (x : V) (n : J) : Option {y : V // rel y x ∧ edge x y} :=
    if h : ∃ y : V, rel y x ∧ step x n = some y then
      some ⟨Classical.choose h, (Classical.choose_spec h).left, n, (Classical.choose_spec h).right⟩
    else none
  have covers (x y : V) (hy : rel y x) (e : edge x y) :
      ∃ n, step x n = some y ∧ en x n = some ⟨y, hy, e⟩ := by
    cases e with
    | intro n hn =>
      have ok : ∃ z : V, rel z x ∧ step x n = some z := ⟨y, hy, hn⟩
      have same : Classical.choose ok = y := Option.some.inj ((Classical.choose_spec ok).right.symm.trans hn)
      refine ⟨n, hn, ?_⟩
      dsimp only [en]
      rw [dif_pos ok]
      exact congrArg some (Subtype.ext same)
  apply wellFounded_pair_coloring rel (InvImage.wf leader wf) edge word split
  intro x prev
  let colors (n : J) : C := match en x n with
    | none => base
    | some z => prev z.val z.property.left
  cases avoid x colors with
  | intro c hc =>
    refine ⟨c, ?_⟩
    intro y hy h
    cases covers x y hy h with
    | intro n data =>
      have val : colors n = prev y hy := by
        change (match en x n with | none => base | some z => prev z.val z.property.left) = _
        rw [data.right]
      exact fun same => hc n ⟨y, data.left⟩ (same.trans val.symm)

/-- A palette escaping every family indexed by J is sufficient. -/
theorem color_indexed_map {V : Type u} {C : Type v} {J : Type w}
    (r : V → V → Prop) (wf : WellFounded r)
    (trich : ∀ x y, r x y ∨ x = y ∨ r y x)
    (minimum : ∀ P : V → Prop, (∃ x, P x) → ∃ x, P x ∧ ∀ y, P y → ¬ r y x)
    (step : V → J → Option V) (base : C)
    (avoid : ∀ g : J → C, ∃ c : C, ∀ n, c ≠ g n) :
    ∃ color : V → C × List J, ∀ x y, x ≠ y → (∃ n, step x n = some y) →
      color x ≠ color y :=
  color_indexed_map_local_palette r wf trich minimum step base (fun _ g => by
    cases avoid g with
    | intro c h => exact ⟨c, fun n _ => h n⟩)

/-- Diagonal complementation gives an escaping palette for every index type. -/
theorem indexed_boolean_sequences_escape {J : Type w} (g : J → J → Bool) :
    ∃ c : J → Bool, ∀ j, c ≠ g j := by
  refine ⟨fun j => !(g j j), ?_⟩
  intro j eq
  have point := congrFun eq j
  change (!(g j j)) = g j j at point
  cases h : g j j <;> simp [h] at point

/-- A concrete proper coloring for arbitrary index types, with no regularity assumption. -/
theorem boolean_coloring_of_indexed_edges {V : Type u} {J : Type w}
    (r : V → V → Prop) (wf : WellFounded r)
    (trich : ∀ x y, r x y ∨ x = y ∨ r y x)
    (minimum : ∀ P : V → Prop, (∃ x, P x) → ∃ x, P x ∧ ∀ y, P y → ¬ r y x)
    (step : V → J → Option V) :
    ∃ color : V → (J → Bool) × List J, ∀ x y, x ≠ y →
      (∃ j, step x j = some y) → color x ≠ color y :=
  color_indexed_map r wf trich minimum step (fun _ => false) indexed_boolean_sequences_escape

end OrdinalRay

#print axioms OrdinalRay.color_indexed_map_local_palette
#print axioms OrdinalRay.color_indexed_map
#print axioms OrdinalRay.indexed_boolean_sequences_escape
#print axioms OrdinalRay.boolean_coloring_of_indexed_edges
