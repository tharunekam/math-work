import FastMachine
import PrimePrefix

namespace A257926Finite.Legendre

private def fusedSmall (n : ℕ) : ℕ := A257926Finite.primePrefix (n+1)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem fused_219187_183 : Machine.fusedRun fusedSmall 183 (Machine.initial 86 219187) = 19454 := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem fused_258678281_64 : Machine.fusedRun fusedSmall 64 (Machine.initial 1866 258678281) = 4156240117368746930197 := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem fused_258678281_512 : Machine.fusedRun fusedSmall 512 (Machine.initial 1866 258678281) = 3123222449241011756309 := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem fused_258678281_10000 : Machine.fusedRun fusedSmall 10000 (Machine.initial 1866 258678281) = 1779597134919420454138164419401762 := by
  decide +kernel

end A257926Finite.Legendre
