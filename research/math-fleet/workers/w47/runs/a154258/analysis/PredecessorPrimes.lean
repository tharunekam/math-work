import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace A154258.PredecessorPrimes

/-- Any interior offset outside the allowed list has a proper divisor. -/
theorem prime_offset_mem {n H : Nat} (allowed : List Nat)
    (cover : ∀ e ≤ H, e ∉ allowed → ∃ d, 1 < d ∧ d < n-e ∧ d ∣ n-e)
    {p : Nat} (prime : p.Prime) (upper : p ≤ n) (lower : n ≤ p+H) :
    n-p ∈ allowed := by
  by_contra miss
  obtain ⟨d, large, small, divides⟩ := cover (n-p) (by omega) miss
  have eqn : n-(n-p)=p := by omega
  rw [eqn] at small divides
  rcases (Nat.dvd_prime prime).mp divides with h | h <;> omega

/-- Exact prime interval shared by all six explicitly represented targets. -/
theorem interval_11528 (p : Nat) (lo : 11503 ≤ p) (hi : p ≤ 11541) :
    p.Prime ↔ p = 11503 ∨ p = 11519 ∨ p = 11527 := by
  interval_cases p <;> norm_num

theorem simultaneous_11528 (s : Nat) :
    (11527 : Nat) + Nat.fib s + Nat.fib 2 ^ 2 = 11528 + Nat.fib s ∧
    (11519 : Nat) + Nat.fib s + Nat.fib 4 ^ 2 = 11528 + Nat.fib s ∧
    (11503 : Nat) + Nat.fib s + Nat.fib 5 ^ 2 = 11528 + Nat.fib s := by
  have ha : Nat.fib 2 ^ 2 = 1 := by decide +kernel
  have hb : Nat.fib 4 ^ 2 = 9 := by decide +kernel
  have hc : Nat.fib 5 ^ 2 = 25 := by decide +kernel
  rw [ha, hb, hc]
  omega

end A154258.PredecessorPrimes

#print axioms A154258.PredecessorPrimes.prime_offset_mem
#print axioms A154258.PredecessorPrimes.interval_11528
#print axioms A154258.PredecessorPrimes.simultaneous_11528
