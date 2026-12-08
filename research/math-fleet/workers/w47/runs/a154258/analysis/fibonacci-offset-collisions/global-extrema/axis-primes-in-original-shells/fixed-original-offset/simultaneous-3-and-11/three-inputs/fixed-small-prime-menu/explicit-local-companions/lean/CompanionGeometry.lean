import CompanionOrders
import GapFortyEight

set_option maxHeartbeats 0
set_option maxRecDepth 1200000
namespace A154258.LocalCompanion

theorem original_two_labels :
    p.Prime ∧ Odd p ∧
    (Odd (Nat.fib 10) ∨ Odd (Nat.fib 3)) ∧ (Odd (Nat.fib 9) ∨ Odd (Nat.fib 5)) ∧
    p + Nat.fib 10 + (Nat.fib 3)^2 = B + 11 ∧
    p + Nat.fib 9 + (Nat.fib 5)^2 = B + 11 ∧
    (∀ i j, p + Nat.fib i ≠ B + Nat.fib j) ∧
    (∀ i j, p + (Nat.fib i)^2 ≠ B + (Nat.fib j)^2) := by
  refine ⟨p_prime,by decide +kernel,Or.inl (by decide),Or.inr (by decide),
    by decide +kernel,by decide +kernel,?_,?_⟩
  · intro i j eq
    unfold B at eq
    exact A154258.GapFortyEight.no_fibonacci_difference i j (by omega)
  · intro i j eq
    unfold B at eq
    exact A154258.GapFortyEight.no_fibonacci_square_difference i j (by omega)

#print axioms original_two_labels
end A154258.LocalCompanion
