prelude
import Support26407ZeroYR58

namespace Support26407ZeroY8
open Support26407ZeroCheck Support26407ZeroValues

def rows : List Row := [Support26407ZeroYR58.r58]

theorem checked : rows.all (valid .y) = true := by
  simp only [rows,List.all_cons,List.all_nil,Support26407ZeroYR58.r58_ok,Bool.true_and]

#print axioms checked
end Support26407ZeroY8
