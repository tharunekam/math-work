import ElementaryOrder

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.SixPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington

theorem prime_44617 : Nat.Prime 44617 := by decide +kernel

#print axioms prime_44617
end A154258.SixPrimeGraph
