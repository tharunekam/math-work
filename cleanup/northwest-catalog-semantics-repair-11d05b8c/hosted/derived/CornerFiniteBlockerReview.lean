import Std.Sat.CNF
import Mathlib.Data.Finset.Card

open Std.Sat
namespace Packing35.CornerBlockerReview

universe u
variable {α : Type u} [DecidableEq α]

def holeValue (H : Finset α) (p : α) : Bool := decide (p ∈ H)

noncomputable def negativeClause (S : Finset α) : CNF.Clause α :=
  S.toList.map fun p => (p, false)

noncomputable def exactClause (region S : Finset α) : CNF.Clause α :=
  negativeClause S ++ ((region \ S).toList.map fun p => (p, true))

theorem negativeClause_eval (S H : Finset α) :
    (negativeClause S).eval (holeValue H) = true ↔ ¬ S ⊆ H := by
  classical
  simp [negativeClause, CNF.Clause.eval, holeValue, Finset.subset_iff, not_forall]

theorem missing_equal_size (S H : Finset α) (sameCard : S.card = H.card)
    (different : S ≠ H) : (negativeClause S).eval (holeValue H) = true := by
  apply (negativeClause_eval S H).2
  intro sub
  exact different (Finset.eq_of_subset_of_card_le sub (by omega))

theorem exactClause_eval (region S H : Finset α) (inside : H ⊆ region) :
    (exactClause region S).eval (holeValue H) = true ↔ H ≠ S := by
  classical
  simp only [exactClause, CNF.Clause.eval, List.any_append, Bool.or_eq_true]
  change (negativeClause S).eval (holeValue H) = true ∨
    ((region \ S).toList.map fun p => (p,true)).any (fun l => holeValue H l.1 == l.2) = true ↔ _
  rw [negativeClause_eval]
  simp only [List.any_map, List.any_eq_true, Finset.mem_toList, Finset.mem_sdiff]
  constructor
  · rintro (outside | ⟨p, ⟨_, hpS⟩, hpH⟩) same
    · apply outside
      simpa [same]
    · have yes : p ∈ H := by simpa [Function.comp_def,holeValue] using hpH
      exact hpS (same ▸ yes)
  · intro different
    by_cases sub : S ⊆ H
    · right
      have reverse : ¬ H ⊆ S := fun back => different (Finset.Subset.antisymm back sub)
      simp only [Finset.subset_iff, not_forall] at reverse
      obtain ⟨p, hpH, hpS⟩ := reverse
      refine ⟨p, ⟨inside hpH, hpS⟩, ?_⟩
      simpa [Function.comp_def,holeValue] using hpH
    · exact Or.inl sub

theorem exactClause_three_vs_two (region S H : Finset α) (inside : H ⊆ region)
    (two : S.card = 2) (three : H.card = 3) :
    (exactClause region S).eval (holeValue H) = true := by
  apply (exactClause_eval region S H inside).2
  intro same
  have eq := congrArg Finset.card same
  omega

#print axioms negativeClause_eval
#print axioms missing_equal_size
#print axioms exactClause_eval
#print axioms exactClause_three_vs_two
end Packing35.CornerBlockerReview
