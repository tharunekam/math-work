prelude
import WellFoundedColoring

/-! A coloring construction for arbitrary countably enumerable directed maps.
The well-order is supplied through its elementary trichotomy and minimum laws. -/

namespace OrdinalRay

universe u v

/-- Apply a finite word of edge indices; the leading index is applied last. -/
def followIndices {V : Type u} (step : V → Nat → Option V) (i : V) : List Nat → Option V
  | [] => some i
  | n :: word => match followIndices step i word with
    | none => none
    | some x => step x n

/-- A countably enumerated directed relation has a proper coloring by C times
the finite words on Nat, for every palette C which escapes every countable list.
No restrictions are imposed on incoming degrees or on the cardinality of V. -/
theorem color_enumerated_map {V : Type u} {C : Type v}
    (r : V → V → Prop) (wf : WellFounded r)
    (trich : ∀ x y, r x y ∨ x = y ∨ r y x)
    (minimum : ∀ P : V → Prop, (∃ x, P x) → ∃ x, P x ∧ ∀ y, P y → ¬ r y x)
    (step : V → Nat → Option V) (base : C)
    (avoid : ∀ g : Nat → C, ∃ c : C, ∀ n, c ≠ g n) :
    ∃ color : V → C × List Nat, ∀ x y, x ≠ y → (∃ n, step x n = some y) →
      color x ≠ color y := by
  let reach (i x : V) := ∃ w, followIndices step i w = some x
  have start (x : V) : reach x x := ⟨[], rfl⟩
  let best (x : V) := minimum (fun i => reach i x) ⟨x, start x⟩
  let leader (x : V) := Classical.choose (best x)
  have spec (x : V) : reach (leader x) x ∧ ∀ i, reach i x → ¬ r i (leader x) :=
    Classical.choose_spec (best x)
  let word (x : V) := Classical.choose (spec x).left
  have trace (x : V) : followIndices step (leader x) (word x) = some x :=
    Classical.choose_spec (spec x).left
  let rel (y x : V) := r (leader y) (leader x)
  let edge (x y : V) := ∃ n, step x n = some y
  have split (x y : V) (ne : x ≠ y) (e : edge x y) : rel y x ∨ word x ≠ word y := by
    cases e with
    | intro n h =>
      have reaches : reach (leader x) y := by
        refine ⟨n :: word x, ?_⟩
        change (match followIndices step (leader x) (word x) with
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
  let en (x : V) (n : Nat) : Option {y : V // rel y x ∧ edge x y} :=
    if h : ∃ y : V, rel y x ∧ step x n = some y then
      some ⟨Classical.choose h, (Classical.choose_spec h).left, n, (Classical.choose_spec h).right⟩
    else none
  have covers (x y : V) (hy : rel y x) (e : edge x y) :
      ∃ n, en x n = some ⟨y, hy, e⟩ := by
    cases e with
    | intro n hn =>
      have ok : ∃ z : V, rel z x ∧ step x n = some z := ⟨y, hy, hn⟩
      have same : Classical.choose ok = y := Option.some.inj ((Classical.choose_spec ok).right.symm.trans hn)
      refine ⟨n, ?_⟩
      dsimp only [en]
      rw [dif_pos ok]
      exact congrArg some (Subtype.ext same)
  exact wellFounded_pair_coloring rel (InvImage.wf leader wf) edge word split
    (available_of_enumeration base avoid rel edge en covers)

end OrdinalRay

#print axioms OrdinalRay.color_enumerated_map
