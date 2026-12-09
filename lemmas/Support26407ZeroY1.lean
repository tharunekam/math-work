prelude
import Support26407ZeroYR5
import Support26407ZeroYR8
import Support26407ZeroYR10

namespace Support26407ZeroY1
open Support26407ZeroCheck Support26407ZeroValues

def rows : List Row := [Support26407ZeroYR5.r5,Support26407ZeroYR5.r6,Support26407ZeroYR8.r8,Support26407ZeroYR8.r9,Support26407ZeroYR10.r10]

theorem checked : rows.all (valid .y) = true := by
  simp only [rows,List.all_cons,List.all_nil,Support26407ZeroYR5.r5_ok,Support26407ZeroYR5.r6_ok,Support26407ZeroYR8.r8_ok,Support26407ZeroYR8.r9_ok,Support26407ZeroYR10.r10_ok,Bool.true_and]

#print axioms checked
end Support26407ZeroY1
