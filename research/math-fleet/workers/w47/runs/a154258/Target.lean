import Mathlib

namespace A154258.Target

def Represented (n : ℕ) : Prop :=
  ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
    (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = n

def Conjecture : Prop := ∀ n : ℕ, 5 ≤ n → Represented n

end A154258.Target
