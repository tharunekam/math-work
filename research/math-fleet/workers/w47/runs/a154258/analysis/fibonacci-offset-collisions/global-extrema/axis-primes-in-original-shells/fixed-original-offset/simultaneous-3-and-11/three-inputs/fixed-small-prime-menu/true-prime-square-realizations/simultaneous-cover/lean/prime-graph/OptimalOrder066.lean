import ElementaryOrder

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington

theorem prime_76721147 : Nat.Prime 76721147 := by decide +kernel

#print axioms prime_76721147
end A154258.OptimalPrimeGraph
