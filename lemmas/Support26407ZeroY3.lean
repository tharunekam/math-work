prelude
import Support26407ZeroYR19
import Support26407ZeroYR21
import Support26407ZeroYR24

namespace Support26407ZeroY3
open Support26407ZeroCheck Support26407ZeroValues

def rows : List Row := [Support26407ZeroYR19.r19,Support26407ZeroYR19.r20,Support26407ZeroYR21.r21,Support26407ZeroYR21.r22,Support26407ZeroYR24.r24]

theorem checked : rows.all (valid .y) = true := by
  simp only [rows,List.all_cons,List.all_nil,Support26407ZeroYR19.r19_ok,Support26407ZeroYR19.r20_ok,Support26407ZeroYR21.r21_ok,Support26407ZeroYR21.r22_ok,Support26407ZeroYR24.r24_ok,Bool.true_and]

#print axioms checked
end Support26407ZeroY3
