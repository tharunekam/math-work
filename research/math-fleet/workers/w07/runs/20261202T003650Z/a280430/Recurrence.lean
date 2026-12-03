import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace A280430

open Finset

/-- The sum published for A280430, with the OEIS index starting at zero.
The two Binet expressions in the entry's program are the Fibonacci
numbers in this formula. -/
def wordLength (j : ℕ) : ℤ :=
  (j : ℤ) + 1 + ∑ k ∈ range (2 * j / 3 + 1),
    (((j : ℤ) - 1) * (Nat.fib (k + 1) : ℤ) - 2 * (Nat.fib k : ℤ) + 2)

/-- The sum telescopes to these two Fibonacci terms and an affine term. -/
def value (j : ℕ) : ℤ :=
  let k := 2 * j / 3
  ((j : ℤ) - 1) * (Nat.fib (k + 3) : ℤ) - 2 * (Nat.fib (k + 2) : ℤ) + 2 * (k : ℤ) + 6

private theorem fibSum (j k : ℕ) :
    (j : ℤ) + 1 + ∑ i ∈ range (k + 1),
      (((j : ℤ) - 1) * (Nat.fib (i + 1) : ℤ) - 2 * (Nat.fib i : ℤ) + 2) =
    ((j : ℤ) - 1) * (Nat.fib (k + 3) : ℤ) -
      2 * (Nat.fib (k + 2) : ℤ) + 2 * (k : ℤ) + 6 := by
  induction k with
  | zero => norm_num; ring
  | succ k ih =>
    rw [sum_range_succ, ← add_assoc, ih]
    have hf : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) :=
      Nat.fib_add_two
    have hg : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) :=
      Nat.fib_add_two
    change _ = ((j : ℤ) - 1) * (Nat.fib (k + 4) : ℤ) -
      2 * (Nat.fib (k + 3) : ℤ) + 2 * ((k + 1 : ℕ) : ℤ) + 6
    rw [hf]
    push_cast
    have hz : (Nat.fib (k + 3) : ℤ) = (Nat.fib (k + 1) : ℤ) + (Nat.fib (k + 2) : ℤ) := by
      exact_mod_cast hg
    rw [hz]
    ring

theorem wordLength_eq_value (j : ℕ) : wordLength j = value j := fibSum j _

/-- Within a fixed triple, every term has a common Fibonacci basis. -/
private theorem value_block (m s : ℕ) :
    value (3 * m + s) =
      (3 * (m : ℤ) + s - 1) *
        ((Nat.fib (2 * m) : ℤ) * Nat.fib (2 * s / 3 + 2) +
         (Nat.fib (2 * m + 1) : ℤ) * Nat.fib (2 * s / 3 + 3)) -
      2 * ((Nat.fib (2 * m) : ℤ) * Nat.fib (2 * s / 3 + 1) +
           (Nat.fib (2 * m + 1) : ℤ) * Nat.fib (2 * s / 3 + 2)) +
      2 * (2 * (m : ℤ) + (2 * s / 3 : ℕ)) + 6 := by
  have h : 2 * (3 * m + s) / 3 = 2 * m + 2 * s / 3 := by omega
  have h3 : 2 * m + 2 * s / 3 + 3 = 2 * m + (2 * s / 3 + 2) + 1 := by omega
  have h2 : 2 * m + 2 * s / 3 + 2 = 2 * m + (2 * s / 3 + 1) + 1 := by omega
  simp only [value, h, h3, h2, Nat.fib_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

/-- The recurrence from the degree-sixteen denominator, valid past its initial terms. -/
theorem recurrence (j : ℕ) :
    value (j+16) - value (j+15) - 7*value (j+13) + 7*value (j+12) +
    17*value (j+10) - 17*value (j+9) - 17*value (j+7) + 17*value (j+6) +
    7*value (j+4) - 7*value (j+3) - value (j+1) + value j = 0 := by
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r : ℕ, r < 3 ∧ j = 3 * m + r :=
    ⟨j / 3, j % 3, Nat.mod_lt _ (by decide), by omega⟩
  interval_cases r <;> simp only [Nat.add_assoc, value_block] <;> norm_num <;> ring

end A280430
