namespace W40CanonicalCases

open OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

theorem first (closed : ∀ v, ¬ Std.Sat.CNF.Sat v (W40Cases.caseCNF true true)) : H1 := by
  intro h hp h67 h78 hl hr hab
  exact W40Cases.outcome_of_case_unsat closed h hp h67 h78 hl hr hab.1 hab.2

theorem second (closed : ∀ v, ¬ Std.Sat.CNF.Sat v (W40Cases.caseCNF true false)) : H2 := by
  intro h hp h67 h78 hl hr hnot ha
  have hb : h 10 11 12 = false := by
    cases e : h 10 11 12 with
    | false => rfl
    | true => exact (hnot ⟨ha,e⟩).elim
  exact W40Cases.outcome_of_case_unsat closed h hp h67 h78 hl hr ha hb

theorem third (closed : ∀ v, ¬ Std.Sat.CNF.Sat v (W40Cases.caseCNF false true)) : H3 := by
  intro h hp h67 h78 hl hr _ hna hc
  have ha : h 12 13 14 = false := by cases e : h 12 13 14 <;> simp_all
  exact W40Cases.outcome_of_case_unsat closed h hp h67 h78 hl hr ha hc

theorem fourth (closed : ∀ v, ¬ Std.Sat.CNF.Sat v (W40Cases.caseCNF false false)) : H4 := by
  intro h hp h67 h78 hl hr _ hna hnc
  have ha : h 12 13 14 = false := by cases e : h 12 13 14 <;> simp_all
  have hc : h 6 9 11 = false := by cases e : h 6 9 11 <;> simp_all
  exact W40Cases.outcome_of_case_unsat closed h hp h67 h78 hl hr ha hc

end W40CanonicalCases
#print axioms W40CanonicalCases.first
#print axioms W40CanonicalCases.second
#print axioms W40CanonicalCases.third
#print axioms W40CanonicalCases.fourth
