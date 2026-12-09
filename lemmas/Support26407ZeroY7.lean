prelude
import Support26407ZeroYR49
import Support26407ZeroYR52
import Support26407ZeroYR56

namespace Support26407ZeroY7
open Support26407ZeroCheck Support26407ZeroValues

def rows : List Row := [Support26407ZeroYR49.r49,Support26407ZeroYR49.r50,Support26407ZeroYR52.r52,Support26407ZeroYR52.r54,Support26407ZeroYR56.r56]

theorem checked : rows.all (valid .y) = true := by
  simp only [rows,List.all_cons,List.all_nil,Support26407ZeroYR49.r49_ok,Support26407ZeroYR49.r50_ok,Support26407ZeroYR52.r52_ok,Support26407ZeroYR52.r54_ok,Support26407ZeroYR56.r56_ok,Bool.true_and]

#print axioms checked
end Support26407ZeroY7
