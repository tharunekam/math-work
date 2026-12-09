prelude
import Support26407ZeroYR25
import Support26407ZeroYR28
import Support26407ZeroYR33

namespace Support26407ZeroY4
open Support26407ZeroCheck Support26407ZeroValues

def rows : List Row := [Support26407ZeroYR25.r25,Support26407ZeroYR25.r26,Support26407ZeroYR28.r28,Support26407ZeroYR28.r32,Support26407ZeroYR33.r33]

theorem checked : rows.all (valid .y) = true := by
  simp only [rows,List.all_cons,List.all_nil,Support26407ZeroYR25.r25_ok,Support26407ZeroYR25.r26_ok,Support26407ZeroYR28.r28_ok,Support26407ZeroYR28.r32_ok,Support26407ZeroYR33.r33_ok,Bool.true_and]

#print axioms checked
end Support26407ZeroY4
