import FormalConjectures.ErdosProblems.«592»

-- Research skeleton only. The complete classification is not proved.
-- Exact upstream pin: 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
-- A final answer must classify the countable exponents mathematically;
-- restating OrdinalCardinalRamsey as the answer is not a solution.

universe u

noncomputable def OMA.answer : Ordinal.{u} → Prop := sorry

theorem OMA.solution :
    Erdos592.erdos_592.answer = OMA.answer → type_of% @Erdos592.erdos_592 := by
  intro h
  rw [h]
  sorry
