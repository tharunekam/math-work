import ElementaryOrder

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.SixPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington

theorem prime_34648829 : Nat.Prime 34648829 := by decide +kernel

#print axioms prime_34648829
end A154258.SixPrimeGraph
