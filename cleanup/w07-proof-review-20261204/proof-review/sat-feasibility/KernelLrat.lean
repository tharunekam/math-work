import Std.Tactic.BVDecide.LRAT.Checker

open Std.Sat Std.Tactic.BVDecide

namespace KernelLrat

def formula : CNF Nat := ⟨#[[(0, true)], [(0, false)]]⟩
def certificate : Array LRAT.IntAction := #[.addEmpty 3 #[1, 2]]

theorem unitContradiction : formula.Unsat :=
  LRAT.check_sound certificate formula (by decide +kernel)

#print axioms unitContradiction

end KernelLrat
