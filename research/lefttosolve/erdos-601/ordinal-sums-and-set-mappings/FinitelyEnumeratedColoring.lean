prelude
import IndexedMapColoring
import Init.Data.List.Lemmas
import Init.Data.Nat.Lemmas

/-! Countable colorings of arbitrary locally finite-valued directed maps. -/

namespace OrdinalRay

universe u

/-- A finite prefix of a natural-valued sequence has a strict numerical upper bound. -/
theorem bounded_nat_prefix (g : Nat → Nat) (n : Nat) :
    ∃ c, ∀ i, i < n → g i < c := by
  induction n with
  | zero => exact ⟨0, fun i h => (Nat.not_lt_zero i h).elim⟩
  | succ n ih =>
    cases ih with
    | intro b earlier =>
      refine ⟨b + (g n + 1), ?_⟩
      intro i hi
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl h => exact Nat.lt_of_lt_of_le (earlier i h) (Nat.le_add_right _ _)
      | inr h =>
        cases h
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_left _ _)

/-- The degree bound may depend on the vertex. Finite successor lists on any
well-order admit a proper coloring by a natural number and a finite list of naturals. -/
theorem color_finitely_enumerated_map {V : Type u}
    (r : V → V → Prop) (wf : WellFounded r)
    (trich : ∀ x y, r x y ∨ x = y ∨ r y x)
    (minimum : ∀ P : V → Prop, (∃ x, P x) → ∃ x, P x ∧ ∀ y, P y → ¬ r y x)
    (out : V → List V) :
    ∃ color : V → Nat × List Nat, ∀ x y, x ≠ y → y ∈ out x → color x ≠ color y := by
  let step (x : V) (n : Nat) : Option V := (out x)[n]?
  have avoid (x : V) (g : Nat → Nat) :
      ∃ c : Nat, ∀ n, (∃ y, step x n = some y) → c ≠ g n := by
    cases bounded_nat_prefix g (out x).length with
    | intro c upper =>
      refine ⟨c, ?_⟩
      intro n hit
      cases hit with
      | intro y hy =>
        have valid : n < (out x).length := (List.getElem?_eq_some_iff.mp hy).choose
        exact Nat.ne_of_gt (upper n valid)
  cases color_indexed_map_local_palette r wf trich minimum step 0 avoid with
  | intro color proper =>
    exact ⟨color, fun x y ne hy => proper x y ne (List.getElem?_of_mem hy)⟩

end OrdinalRay

#print axioms OrdinalRay.bounded_nat_prefix
#print axioms OrdinalRay.color_finitely_enumerated_map
