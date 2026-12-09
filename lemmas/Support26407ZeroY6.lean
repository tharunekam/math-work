prelude
import Support26407ZeroYR40
import Support26407ZeroYR42
import Support26407ZeroYR48

namespace Support26407ZeroY6
open Support26407ZeroCheck Support26407ZeroValues

def rows : List Row := [Support26407ZeroYR40.r40,Support26407ZeroYR40.r41,Support26407ZeroYR42.r42,Support26407ZeroYR42.r44,Support26407ZeroYR48.r48]

theorem checked : rows.all (valid .y) = true := by
  simp only [rows,List.all_cons,List.all_nil,Support26407ZeroYR40.r40_ok,Support26407ZeroYR40.r41_ok,Support26407ZeroYR42.r42_ok,Support26407ZeroYR42.r44_ok,Support26407ZeroYR48.r48_ok,Bool.true_and]

#print axioms checked
end Support26407ZeroY6
