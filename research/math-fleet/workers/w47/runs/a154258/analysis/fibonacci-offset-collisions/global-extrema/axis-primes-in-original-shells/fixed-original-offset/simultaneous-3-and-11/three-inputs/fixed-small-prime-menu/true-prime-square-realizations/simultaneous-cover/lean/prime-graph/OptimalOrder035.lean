import ElementaryOrder

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington

theorem prime_88457599 : Nat.Prime 88457599 := by decide +kernel

#print axioms prime_88457599
end A154258.OptimalPrimeGraph
