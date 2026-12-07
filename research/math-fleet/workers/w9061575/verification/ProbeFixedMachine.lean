import FixedMachine
import PrimePrefix

namespace A257926Finite.Legendre
private def p (n : ℕ) : ℕ := A257926Finite.primePrefix (n+1)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem fixed_219187_127 : Machine.fixedRun p 127 (Machine.initial 86 219187) = 19454 := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem fixed_258678281_64 : Machine.fixedRun p 64 (Machine.initial 1866 258678281) = 4156240117368746930197 := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem fixed_258678281_512 : Machine.fixedRun p 512 (Machine.initial 1866 258678281) = 3123222449241011756309 := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem fixed_258678281_10000 : Machine.fixedRun p 10000 (Machine.initial 1866 258678281) = 7514540537623115994918987677802338619070383575 := by
  decide +kernel

end A257926Finite.Legendre
