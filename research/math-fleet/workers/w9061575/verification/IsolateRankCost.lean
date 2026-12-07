import Eval
import Numbers

namespace A257926Finite.Legendre

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem arithmetic_only : evalPhi (fun i => i+11) id id 200000 86 219187 = 0 := by decide +kernel
private theorem prime_cutoffs_only : evalPhi cutoff id id 200000 86 219187 = 75594 := by decide +kernel

end A257926Finite.Legendre
