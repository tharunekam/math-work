import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic

namespace A154258.GapFortyEight

private theorem gap_of_twelve {i j : ℕ} (hi : 12 ≤ i) (hj : j < i) :
    Nat.fib j + 55 ≤ Nat.fib i := by
  let k := i - 2
  have hk : 10 ≤ k := by dsimp [k]; omega
  have hi' : k + 2 = i := by dsimp [k]; omega
  have hj' : j ≤ k + 1 := by omega
  have hl : 55 ≤ Nat.fib k := Nat.fib_mono hk
  have hr := Nat.fib_mono hj'
  have rec' : Nat.fib i = Nat.fib k + Nat.fib (k + 1) := by
    rw [← hi', Nat.fib_add_two]
  omega

theorem no_fibonacci_difference (i j : ℕ) : Nat.fib i ≠ Nat.fib j + 48 := by
  intro h
  have hj : j < i := by
    by_contra! hij
    have := Nat.fib_mono hij
    omega
  by_cases hi : 12 ≤ i
  · have := gap_of_twelve hi hj
    omega
  · have finite : ∀ a b : Fin 12, Nat.fib a.val ≠ Nat.fib b.val + 48 := by decide +kernel
    exact finite ⟨i, by omega⟩ ⟨j, by omega⟩ h

theorem no_fibonacci_square_difference (i j : ℕ) :
    (Nat.fib i)^2 ≠ (Nat.fib j)^2 + 48 := by
  intro h
  have hj : j < i := by
    by_contra! hij
    have hle := Nat.pow_le_pow_left (Nat.fib_mono hij) 2
    omega
  by_cases hi : 12 ≤ i
  · have le := Nat.pow_le_pow_left (gap_of_twelve hi hj) 2
    nlinarith
  · have finite : ∀ a b : Fin 12, (Nat.fib a.val)^2 ≠ (Nat.fib b.val)^2 + 48 := by
      decide +kernel
    exact finite ⟨i, by omega⟩ ⟨j, by omega⟩ h

/-- Both eligible pairs yield the same original prime. Its displacement from the
prime square lies on neither Fibonacci axis, even allowing indices 0 and 1. -/
theorem two_nonaxis_representations {m p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (h : p + 48 = m^2) :
    p.Prime ∧ Odd p ∧
    (Odd (Nat.fib 10) ∨ Odd (Nat.fib 3)) ∧
    (Odd (Nat.fib 9) ∨ Odd (Nat.fib 5)) ∧
    p + Nat.fib 10 + (Nat.fib 3)^2 = m^2 + 11 ∧
    p + Nat.fib 9 + (Nat.fib 5)^2 = m^2 + 11 ∧
    (∀ i j, p + Nat.fib i ≠ m^2 + Nat.fib j) ∧
    (∀ i j, p + (Nat.fib i)^2 ≠ m^2 + (Nat.fib j)^2) := by
  refine ⟨hp, hodd, Or.inl (by decide), Or.inr (by decide), ?_, ?_, ?_, ?_⟩
  · change p + 55 + 4 = m^2 + 11
    omega
  · change p + 34 + 25 = m^2 + 11
    omega
  · intro i j eq
    exact no_fibonacci_difference i j (by omega)
  · intro i j eq
    exact no_fibonacci_square_difference i j (by omega)

#print axioms no_fibonacci_difference
#print axioms no_fibonacci_square_difference
#print axioms two_nonaxis_representations
end A154258.GapFortyEight
