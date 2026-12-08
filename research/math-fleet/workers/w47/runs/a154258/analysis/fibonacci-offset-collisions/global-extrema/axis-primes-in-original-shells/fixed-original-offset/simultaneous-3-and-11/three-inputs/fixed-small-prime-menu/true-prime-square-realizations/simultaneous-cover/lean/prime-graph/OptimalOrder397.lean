import ElementaryOrder

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington

theorem prime_439 : Nat.Prime 439 := by decide +kernel

#print axioms prime_439
end A154258.OptimalPrimeGraph
