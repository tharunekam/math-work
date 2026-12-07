prelude
import Init.Data.Nat.Lemmas
import Init.Data.List.Basic

/-! Finite deletions in a sum of natural-number blocks. -/

namespace OrdinalRay

universe u

/-- All points in a finite list of blocks and levels lie below one common level. -/
theorem finite_levels_bounded {I : Type u} (bad : List (I × Nat)) :
    ∃ k : Nat, ∀ p, p ∈ bad → p.2 < k := by
  induction bad with
  | nil =>
    refine ⟨0, ?_⟩
    intro p h
    cases h
  | cons a rest ih =>
    cases ih with
    | intro k bound =>
      refine ⟨k + (a.2 + 1), ?_⟩
      intro p h
      cases h with
      | head => exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_left _ _)
      | tail _ tail => exact Nat.lt_of_lt_of_le (bound p tail) (Nat.le_add_right _ _)

/-- Simultaneously translating all natural-number coordinates embeds the entire
lexicographic relation into the complement of any finite list of points. This works
for every relation on the index type, including an empty family of blocks. -/
theorem translate_away_finite_blocks {I : Type u} (r : I → I → Prop) (bad : List (I × Nat)) :
    ∃ f : I × Nat → I × Nat, (∀ p q, f p = f q → p = q) ∧
      (∀ p q, (r (f p).1 (f q).1 ∨ (f p).1 = (f q).1 ∧ (f p).2 < (f q).2) ↔
        (r p.1 q.1 ∨ p.1 = q.1 ∧ p.2 < q.2)) ∧ ∀ p, f p ∉ bad := by
  cases finite_levels_bounded bad with
  | intro k bound =>
    let f (p : I × Nat) := (p.1, p.2 + k)
    refine ⟨f, ?_, ?_, ?_⟩
    · intro p q h
      cases p with
      | mk i x =>
        cases q with
        | mk j y =>
          have ij : i = j := congrArg Prod.fst h
          cases ij
          exact congrArg (Prod.mk i) (Nat.add_right_cancel (congrArg Prod.snd h))
    · intro p q
      exact or_congr Iff.rfl (and_congr Iff.rfl Nat.add_lt_add_iff_right)
    · intro p hit
      exact Nat.not_lt_of_ge (Nat.le_add_left k p.2) (bound (f p) hit)

end OrdinalRay

#print axioms OrdinalRay.finite_levels_bounded
#print axioms OrdinalRay.translate_away_finite_blocks
