prelude
import Support26407ZeroYR34
import Support26407ZeroYR36
import Support26407ZeroYR38

namespace Support26407ZeroY5
open Support26407ZeroCheck Support26407ZeroValues

def rows : List Row := [Support26407ZeroYR34.r34,Support26407ZeroYR34.r35,Support26407ZeroYR36.r36,Support26407ZeroYR36.r37,Support26407ZeroYR38.r38]

theorem checked : rows.all (valid .y) = true := by
  simp only [rows,List.all_cons,List.all_nil,Support26407ZeroYR34.r34_ok,Support26407ZeroYR34.r35_ok,Support26407ZeroYR36.r36_ok,Support26407ZeroYR36.r37_ok,Support26407ZeroYR38.r38_ok,Bool.true_and]

#print axioms checked
end Support26407ZeroY5
