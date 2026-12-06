import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace W390QuartetHitting

/-- Quartet indices ruled out by each of the twelve witness hosts. -/
def badIndices (w : Fin 12) : Finset (Fin 15) :=
  match w.val with
  | 0 => {7}
  | 1 => {9}
  | 2 => {10}
  | 3 => {11}
  | 4 => {13}
  | 5 => {14}
  | 6 => {2, 5}
  | 7 => {2, 8}
  | 8 => {5, 8}
  | 9 => {2, 12}
  | 10 => {5, 12}
  | _ => {6, 8, 12}

private def forced : Finset (Fin 15) := {7, 9, 10, 11, 13, 14}

/-- Six singleton rows force six different indices. If 2 or 5 is omitted,
the pair rows force the other one and both 8 and 12. If 2 and 5 both
occur, the last row supplies a third distinct index. -/
theorem lower (T : Finset (Fin 15))
    (hit : ∀ w : Fin 12, ∃ i ∈ badIndices w, i ∈ T) : 9 ≤ T.card := by
  have singleton_rows : ∀ i ∈ forced, ∃ w : Fin 12, badIndices w = {i} := by decide +kernel
  have base : forced ⊆ T := by
    intro i hi
    obtain ⟨w, hw⟩ := singleton_rows i hi
    obtain ⟨j, hj, hjT⟩ := hit w
    rw [hw, Finset.mem_singleton] at hj
    exact hj ▸ hjT
  have pair (w : Fin 12) (a b : Fin 15) (hw : badIndices w = {a,b}) :
      a ∈ T ∨ b ∈ T := by
    obtain ⟨j, hj, hjT⟩ := hit w
    rw [hw, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with eq | eq
    · exact Or.inl (eq ▸ hjT)
    · exact Or.inr (eq ▸ hjT)
  have nine (a b c : Fin 15) (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
      (hsize : (insert a (insert b (insert c forced))).card = 9) : 9 ≤ T.card := by
    rw [← hsize]
    exact Finset.card_le_card (Finset.insert_subset ha
      (Finset.insert_subset hb (Finset.insert_subset hc base)))
  by_cases ha : (2 : Fin 15) ∈ T
  · by_cases hb : (5 : Fin 15) ∈ T
    · obtain ⟨i, hi, hiT⟩ := hit 11
      have sizes : ∀ j ∈ badIndices 11,
          (insert (2 : Fin 15) (insert 5 (insert j forced))).card = 9 := by decide +kernel
      exact nine 2 5 i ha hb hiT (sizes i hi)
    · exact nine 2 8 12 ha ((pair 8 5 8 rfl).resolve_left hb)
        ((pair 10 5 12 rfl).resolve_left hb) (by decide +kernel)
  · exact nine 5 8 12 ((pair 6 2 5 rfl).resolve_left ha)
      ((pair 7 2 8 rfl).resolve_left ha) ((pair 9 2 12 rfl).resolve_left ha) (by decide +kernel)

end W390QuartetHitting
