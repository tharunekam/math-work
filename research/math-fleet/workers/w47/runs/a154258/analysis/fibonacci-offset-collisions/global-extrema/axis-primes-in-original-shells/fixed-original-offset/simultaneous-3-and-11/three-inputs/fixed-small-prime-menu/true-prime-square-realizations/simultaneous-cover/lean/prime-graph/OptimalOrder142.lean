import ElementaryOrder

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington

theorem prime_4789 : Nat.Prime 4789 := by decide +kernel

#print axioms prime_4789
end A154258.OptimalPrimeGraph
