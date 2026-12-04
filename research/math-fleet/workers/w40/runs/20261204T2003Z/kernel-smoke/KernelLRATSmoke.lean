import Mathlib

/- A standalone environment smoke check. This file is not an OMA submission,
   and has not yet been run in the pinned Lean environment. -/
namespace W40KernelLRATSmoke

def formula : Std.Sat.CNF Nat :=
  { clauses := #[[(1, true)], [(1, false)]] }

def certificate : Array Std.Tactic.BVDecide.LRAT.IntAction :=
  #[.addEmpty 3 #[1, 2]]

theorem certificate_checks :
    Std.Tactic.BVDecide.LRAT.check certificate formula = true := by
  decide +kernel

theorem contradiction : formula.Unsat :=
  Std.Tactic.BVDecide.LRAT.check_sound certificate formula certificate_checks

end W40KernelLRATSmoke

#print axioms W40KernelLRATSmoke.certificate_checks
#print axioms W40KernelLRATSmoke.contradiction
