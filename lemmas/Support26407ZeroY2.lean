prelude
import Support26407ZeroYR12
import Support26407ZeroYR16
import Support26407ZeroYR18

namespace Support26407ZeroY2
open Support26407ZeroCheck Support26407ZeroValues

def rows : List Row := [Support26407ZeroYR12.r12,Support26407ZeroYR12.r14,Support26407ZeroYR16.r16,Support26407ZeroYR16.r17,Support26407ZeroYR18.r18]

theorem checked : rows.all (valid .y) = true := by
  simp only [rows,List.all_cons,List.all_nil,Support26407ZeroYR12.r12_ok,Support26407ZeroYR12.r14_ok,Support26407ZeroYR16.r16_ok,Support26407ZeroYR16.r17_ok,Support26407ZeroYR18.r18_ok,Bool.true_and]

#print axioms checked
end Support26407ZeroY2
