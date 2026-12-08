import OMAStatements.S_mo_353150

open OMA.S_mo_353150

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_353150.main := by
  intro x y z
  have rowThree : tableaux [3] row = 1 := by decide
  have rowOneTwo : tableaux [1, 2] row = 1 := by decide
  have rowSingles : tableaux [1, 1, 1] row = 1 := by decide
  have hookThree : tableaux [3] hook = 1 := by decide
  have hookOneTwo : tableaux [1, 2] hook = 2 := by decide
  have hookSingles : tableaux [1, 1, 1] hook = 2 := by decide
  have columnThree : tableaux [3] column = 1 := by decide
  have columnOneTwo : tableaux [1, 2] column = 1 := by decide
  have columnSingles : tableaux [1, 1, 1] column = 1 := by decide
  refine ⟨?_, ?_, ?_⟩
  · simp [expand, schur3, schur21, rowThree, rowOneTwo, rowSingles] <;> ring
  · simp [expand, schur3, schur21, hookThree, hookOneTwo, hookSingles] <;> ring
  · simp [expand, schur3, schur21, columnThree, columnOneTwo, columnSingles] <;> ring
