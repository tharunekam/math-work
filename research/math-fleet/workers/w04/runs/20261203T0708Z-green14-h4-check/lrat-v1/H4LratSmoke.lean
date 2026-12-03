import Std.Tactic.BVDecide.LRAT.Checker

namespace H4LratSmoke

private def formula : Std.Sat.CNF Nat :=
  ⟨#[[(0, true)], [(0, false)]]⟩

private def certificate : Array Std.Tactic.BVDecide.LRAT.IntAction :=
  #[.addEmpty 3 #[1, 2]]

theorem unsat : formula.Unsat :=
  Std.Tactic.BVDecide.LRAT.check_sound certificate formula (by decide +kernel)

#check (unsat : formula.Unsat)
#print "H4_LRAT_SMOKE_2459b687343447688b4a96ec3f663726"
#print axioms unsat

end H4LratSmoke
