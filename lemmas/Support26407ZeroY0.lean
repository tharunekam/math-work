prelude
import Support26407ZeroYR0
import Support26407ZeroYR1
import Support26407ZeroYR3

namespace Support26407ZeroY0
open Support26407ZeroCheck Support26407ZeroValues

def rows : List Row := [Support26407ZeroYR0.r0,Support26407ZeroYR1.r1,Support26407ZeroYR1.r2,Support26407ZeroYR3.r3,Support26407ZeroYR3.r4]

theorem checked : rows.all (valid .y) = true := by
  simp only [rows,List.all_cons,List.all_nil,Support26407ZeroYR0.r0_ok,Support26407ZeroYR1.r1_ok,Support26407ZeroYR1.r2_ok,Support26407ZeroYR3.r3_ok,Support26407ZeroYR3.r4_ok,Bool.true_and]

#print axioms checked
end Support26407ZeroY0
