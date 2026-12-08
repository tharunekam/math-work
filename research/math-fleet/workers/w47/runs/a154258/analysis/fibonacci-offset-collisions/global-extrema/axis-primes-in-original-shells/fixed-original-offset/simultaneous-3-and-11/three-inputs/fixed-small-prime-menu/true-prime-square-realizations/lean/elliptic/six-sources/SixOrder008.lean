import ElementaryOrder

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.SixPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington

theorem prime_401 : Nat.Prime 401 := by decide +kernel

#print axioms prime_401
end A154258.SixPrimeGraph
