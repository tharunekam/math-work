import WitegRejectedCover

namespace WitegRejectedCover
open WitegForest

/-- Select the open rows after checking a collection of concrete inputs. -/
def remaining (rows checked : List Nat) : List Nat :=
  rows.filter (fun w => !checked.contains w)

theorem rowProofs_iff {mode : Mode} (rows : List Nat) :
    RowProofs mode rows ↔ ∀ w ∈ rows, (searchMode w 53 mode).unresolved = 0 := by
  induction rows with
  | nil => simp [RowProofs]
  | cons v vs ih =>
    simp only [RowProofs, ih, List.mem_cons]
    constructor
    · rintro ⟨head, tail⟩ w (rfl | h)
      · exact head
      · exact tail w h
    · intro all
      exact ⟨all v (Or.inl rfl), fun w hw => all w (Or.inr hw)⟩

/-- Independent certificates for rows may be delivered in any order. -/
theorem merge_checked {mode : Mode} {rows checked : List Nat}
    (done : RowProofs mode checked) (rest : RowProofs mode (remaining rows checked)) :
    RowProofs mode rows := by
  apply (rowProofs_iff rows).2
  intro w hw
  by_cases checkedAlready : w ∈ checked
  · exact (rowProofs_iff checked).1 done w checkedAlready
  · apply (rowProofs_iff _).1 rest w
    simp [remaining, hw, checkedAlready]

#print axioms merge_checked
end WitegRejectedCover
