import FormalConjectures.ErdosProblems.«77»

-- Research skeleton only. This file is NOT ready for submission.
-- Credit: @tharunekam
-- The value is unknown; choosing a definition involving diagonalRamsey would
-- restate the question and is not an admissible answer.
noncomputable def OMA.answer : ℝ := by
  sorry

theorem OMA.solution : Erdos77.erdos_77.answer = OMA.answer →
    type_of% @Erdos77.erdos_77 := by
  intro h
  rw [h]
  sorry
