import GapFortyEight
import TruePrime1536

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace A154258.TruePrime1536Geometry
open A154258.TruePrime1536

theorem certified_double_representation :
    root.Prime ∧ residual.Prime ∧ Odd residual ∧
    (Odd (Nat.fib 10) ∨ Odd (Nat.fib 3)) ∧
    (Odd (Nat.fib 9) ∨ Odd (Nat.fib 5)) ∧
    residual + Nat.fib 10 + (Nat.fib 3)^2 = root^2 + 11 ∧
    residual + Nat.fib 9 + (Nat.fib 5)^2 = root^2 + 11 ∧
    (∀ i j, residual + Nat.fib i ≠ root^2 + Nat.fib j) ∧
    (∀ i j, residual + (Nat.fib i)^2 ≠ root^2 + (Nat.fib j)^2) := by
  exact ⟨root_prime, A154258.GapFortyEight.two_nonaxis_representations residual_prime
    (by decide +kernel) (by decide +kernel)⟩

#print axioms certified_double_representation
end A154258.TruePrime1536Geometry
