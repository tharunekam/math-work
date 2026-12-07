import PrimeSquareNineFibonacci

namespace SunA154258.SevenRoughExample

def factors : List (ℕ × ℕ × ℕ) := [(2,223,1029113),(12,8293,27673),(20,1471,156011),(54,457,502171),(60,179,1282079),(62,2621,87559),(80,229,1002149)]

set_option maxRecDepth 64000
set_option maxHeartbeats 30000000

theorem prime_root : Nat.Prime 15149 := by decide +kernel

/-- The seven admissible residuals have fourteen different prime factors, all at least 179. -/
theorem factor_checks :
    factors.length=7 ∧ (factors.flatMap (fun v => [v.2.1,v.2.2])).Nodup ∧
    factors.all (fun v => decide (v.1∈NineFibonacciResiduals.offsets ∧
      179≤v.2.1 ∧ v.2.1<v.2.2 ∧ v.2.1.Prime ∧ v.2.2.Prime ∧
      15149^2-v.1=v.2.1*v.2.2))=true := by decide +kernel

/-- The same A154258 input has another, genuine, odd prime summand. -/
theorem prime_representation :
    Nat.Prime 229492171 ∧ Odd 229492171 ∧ (Odd (Nat.fib 9) ∨ Odd (Nat.fib 2)) ∧
    229492171 + Nat.fib 9 + (Nat.fib 2)^2 = 229492206 ∧
    229492206 = 15149^2+5 := by
  refine ⟨by decide +kernel, Nat.odd_iff.mpr (by decide), Or.inr (Nat.odd_iff.mpr (by decide)),
    ?_, by decide⟩
  decide +kernel

#print axioms factor_checks
#print axioms prime_representation
end SunA154258.SevenRoughExample
