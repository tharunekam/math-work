import Std.Tactic.BVDecide.LRAT.Internal.Formula.Instance
import Std.Tactic.BVDecide.LRAT.Internal.LRATCheckerSound

namespace H4LratTypedSmoke

open Std.Tactic.BVDecide.LRAT
open Std.Tactic.BVDecide.LRAT.Internal

private def variableOne : PosFin 2 := ⟨1, by decide⟩

private def clauses : Array (Option (DefaultClause 2)) :=
  #[none, some (DefaultClause.unit (variableOne, true)),
    some (DefaultClause.unit (variableOne, false))]

private def formula : DefaultFormula 2 := DefaultFormula.ofArray clauses

private def certificate : List (Action (DefaultClause 2) (PosFin 2)) :=
  [.addEmpty 3 #[1, 2]]

private theorem wellFormed :
    ∀ a ∈ certificate, WellFormedAction a := by
  intro a member
  simp only [certificate, List.mem_cons, List.not_mem_nil, or_false] at member
  subst a
  trivial

theorem unsat : Unsatisfiable (PosFin 2) formula :=
  lratCheckerSound formula (DefaultFormula.readyForRupAdd_ofArray clauses)
    (DefaultFormula.readyForRatAdd_ofArray clauses) certificate wellFormed (by decide +kernel)

#check (unsat : Unsatisfiable (PosFin 2) formula)
#print "H4_LRAT_TYPED_1d9846bbeeb342e387bb69eabec32338"
#print axioms unsat

end H4LratTypedSmoke
