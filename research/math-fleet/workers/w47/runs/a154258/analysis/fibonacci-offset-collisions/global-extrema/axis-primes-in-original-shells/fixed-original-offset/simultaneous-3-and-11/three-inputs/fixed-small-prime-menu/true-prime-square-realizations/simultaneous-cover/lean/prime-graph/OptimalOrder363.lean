import ElementaryOrder

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington

theorem prime_6217 : Nat.Prime 6217 := by decide +kernel

#print axioms prime_6217
end A154258.OptimalPrimeGraph
