import ElementaryOrder

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.SixPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington

theorem prime_424423 : Nat.Prime 424423 := by decide +kernel

#print axioms prime_424423
end A154258.SixPrimeGraph
