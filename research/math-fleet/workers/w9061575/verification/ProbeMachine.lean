import Machine
import PrefixData

namespace A257926Finite.Legendre

private def probePi (n : ℕ) : ℕ := A257926Finite.PrefixData.primePrefix (n+1)

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem vm_219187_first64 : Machine.run probePi 64 (Machine.initial 86 219187) = 124516463907126115238 := by decide +kernel

theorem vm_219187_first512 : Machine.run probePi 367 (Machine.initial 86 219187) = 19454 := by decide +kernel

theorem vm_258678281_first64 : Machine.run probePi 64 (Machine.initial 1866 258678281) = 4230027093663585139668 := by decide +kernel

theorem vm_258678281_first512 : Machine.run probePi 512 (Machine.initial 1866 258678281) = 3713518259599717628358 := by decide +kernel

end A257926Finite.Legendre
