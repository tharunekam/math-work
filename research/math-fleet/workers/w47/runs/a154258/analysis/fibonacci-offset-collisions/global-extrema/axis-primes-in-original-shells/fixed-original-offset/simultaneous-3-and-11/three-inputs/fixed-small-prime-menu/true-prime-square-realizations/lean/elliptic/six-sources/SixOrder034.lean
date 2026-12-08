import ElementaryOrder

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.SixPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington

theorem prime_1087 : Nat.Prime 1087 := by decide +kernel

#print axioms prime_1087
end A154258.SixPrimeGraph
