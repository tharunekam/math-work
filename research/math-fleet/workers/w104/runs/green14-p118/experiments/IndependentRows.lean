import ExplicitWitness

namespace Green14Direct

private theorem selectedRed {c : Nat → Bool} (nr : NoRedTriples c) (nb : NoBlueRuns c)
    {s : RawMarks} (good : s.Valid c) (row : BoardRow) (skip : Option Nat) (hints : Nat)
    (closed : rowMarked s row skip hints = true) : ∃ p, skip=some p ∧ c p=true := by
  obtain ⟨i,red⟩ := nb row.start row.distance row.positive row.inside
  have flag := List.all_eq_true.mp closed i.val (List.mem_range.mpr i.isLt)
  simp only [Bool.or_eq_true,beq_iff_eq,cell] at flag
  rcases flag with same | explicit | triangle
  · exact ⟨_,same.symm,red⟩
  · rw [good.2 _ explicit] at red
    contradiction
  · rw [apBlue_sound nr good _ _ _ triangle] at red
    contradiction


def Refutes (s : RawMarks) : Prop :=
  ∀ c, NoRedTriples c → NoBlueRuns c → s.Valid c → False

theorem emptyRefutes (s : RawMarks) (row : BoardRow) (hints : Nat)
    (closed : rowMarked s row none hints = true) : Refutes s := by
  intro c nr nb good
  exact WitnessTrace.sound nr nb (.conflict row hints) s good closed

theorem singleRefutes (s : RawMarks) (row : BoardRow) (p hints : Nat)
    (closed : rowMarked s row (some p) hints = true)
    (next : Refutes (addRaw s p true)) : Refutes s := by
  intro c nr nb good
  obtain ⟨x,eq,red⟩ := selectedRed nr nb good row (some p) hints closed
  have same := Option.some.inj eq
  exact next c nr nb (addRaw_valid good p true (same ▸ red))

theorem branchRefutes (s : RawMarks) (p : Nat)
    (yes : Refutes (addRaw s p true)) (no : Refutes (addRaw s p false)) : Refutes s := by
  intro c nr nb good
  cases eq : c p with
  | true => exact yes c nr nb (addRaw_valid good p true eq)
  | false => exact no c nr nb (addRaw_valid good p false eq)

theorem originalRefutes (pins : List (Fin 218 × Bool)) (root : Refutes (rawPins pins)) : SolvedPins pins := by
  intro c nr nb good
  exact root c nr nb (rawPins_valid pins good)

#print axioms singleRefutes
#print axioms originalRefutes
end Green14Direct
