import ElementaryOrder

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.SixPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington

theorem prime_61979 : Nat.Prime 61979 := by decide +kernel

#print axioms prime_61979
end A154258.SixPrimeGraph
