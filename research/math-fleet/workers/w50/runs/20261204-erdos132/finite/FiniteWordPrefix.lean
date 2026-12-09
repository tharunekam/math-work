import Mathlib

namespace Erdos132.FiniteWordPrefix

def Normalized {m k : ℕ} (word : Fin m → Fin k) : Prop :=
  ∀ (i : Fin m) (r : Fin k), r.val < (word i).val →
    ∃ j : Fin m, j < i ∧ word j = r

def maximum {k : ℕ} : List (Fin k) → ℕ
  | [] => 0
  | head :: tail => max head.val (maximum tail)

theorem member_le_maximum {k : ℕ} {value : Fin k} {prefix : List (Fin k)}
    (member : value ∈ prefix) : value.val ≤ maximum prefix := by
  induction prefix with
  | nil => simp at member
  | cons head tail tail_bound =>
    rcases List.mem_cons.mp member with same | later
    · subst value
      exact Nat.le_max_left _ _
    · exact le_trans (tail_bound later) (Nat.le_max_right _ _)

theorem first_zero {m k : ℕ} (word : Fin (m + 1) → Fin k)
    (normalized : Normalized word) : (word 0).val = 0 := by
  by_cases positive : 0 < (word 0).val
  · let r : Fin k := ⟨0, lt_trans positive (word 0).isLt⟩
    obtain ⟨j, earlier, _⟩ := normalized 0 r positive
    change j.val < 0 at earlier
    omega
  · omega

theorem next_bound {m k : ℕ} (word : Fin m → Fin k)
    (normalized : Normalized word) (index : Fin m) (prefix : List (Fin k))
    (contains_previous : ∀ j : Fin m, j < index → word j ∈ prefix) :
    (word index).val < min k (maximum prefix + 2) := by
  apply Nat.lt_min.mpr
  refine ⟨(word index).isLt, ?_⟩
  by_contra too_large
  have smaller : maximum prefix + 1 < (word index).val := by omega
  let r : Fin k := ⟨maximum prefix + 1, lt_trans smaller (word index).isLt⟩
  obtain ⟨j, earlier, equal⟩ := normalized index r smaller
  have below := member_le_maximum (contains_previous j earlier)
  have value := congrArg Fin.val equal
  change (word j).val = maximum prefix + 1 at value
  omega

end Erdos132.FiniteWordPrefix

#print axioms Erdos132.FiniteWordPrefix.member_le_maximum
#print axioms Erdos132.FiniteWordPrefix.first_zero
#print axioms Erdos132.FiniteWordPrefix.next_bound
