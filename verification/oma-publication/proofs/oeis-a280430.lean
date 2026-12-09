import OMAStatements.S_oeis_a280430

/-!
Proof of R. J. Mathar's generating-function conjecture for OEIS A280430.
The registered sequence is independently specified using Fibonacci numbers.
All residue classes have the stated order-sixteen recurrence; the initial
sixteen coefficients supply the numerator. The final theorem proves the
entire registered target, not a finite range.
-/

namespace A280430Proof
open OMA.S_oeis_a280430

/-- Within a fixed triple, every term has a common Fibonacci basis. -/
private theorem a_block (m s : ℕ) :
    a (3 * m + s) =
      (3 * (m : ℤ) + s - 1) *
        ((Nat.fib (2 * m) : ℤ) * Nat.fib (2 * s / 3 + 2) +
         (Nat.fib (2 * m + 1) : ℤ) * Nat.fib (2 * s / 3 + 3)) -
      2 * ((Nat.fib (2 * m) : ℤ) * Nat.fib (2 * s / 3 + 1) +
           (Nat.fib (2 * m + 1) : ℤ) * Nat.fib (2 * s / 3 + 2)) +
      2 * (2 * (m : ℤ) + (2 * s / 3 : ℕ)) + 6 := by
  have h : 2 * (3 * m + s) / 3 = 2 * m + 2 * s / 3 := by omega
  have h3 : 2 * m + 2 * s / 3 + 3 = 2 * m + (2 * s / 3 + 2) + 1 := by omega
  have h2 : 2 * m + 2 * s / 3 + 2 = 2 * m + (2 * s / 3 + 1) + 1 := by omega
  simp only [a, fibAt, idx, h, h3, h2, Nat.fib_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

/-- The recurrence from the degree-sixteen denominator, valid past its initial terms. -/
theorem recurrence (j : ℕ) :
    a (j+16) - a (j+15) - 7*a (j+13) + 7*a (j+12) +
    17*a (j+10) - 17*a (j+9) - 17*a (j+7) + 17*a (j+6) +
    7*a (j+4) - 7*a (j+3) - a (j+1) + a j = 0 := by
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r : ℕ, r < 3 ∧ j = 3 * m + r :=
    ⟨j / 3, j % 3, Nat.mod_lt _ (by decide), by omega⟩
  interval_cases r <;> simp only [Nat.add_assoc, a_block] <;> norm_num <;> ring

end A280430Proof

open OMA.S_oeis_a280430

theorem OMA.solution : type_of% @OMA.S_oeis_a280430.main := by
  intro j
  by_cases h : j < 16
  · interval_cases j <;> decide +kernel
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 16 := ⟨j-16, by omega⟩
    have hn : numerator (k+16) = 0 := by
      unfold numerator
      rw [List.getElem?_eq_none] <;> first | rfl | (change 15 ≤ k + 16; omega)
    rw [hn]
    have hs (i : ℕ) (hi : i ≤ 16) :
        (if i ≤ k + 16 then a (k + 16 - i) else 0) = a (k + (16 - i)) := by
      rw [if_pos (show i ≤ k + 16 by omega), show k + 16 - i = k + (16 - i) by omega]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [hs 0 (by decide), hs 1 (by decide), hs 2 (by decide), hs 3 (by decide), hs 4 (by decide), hs 5 (by decide), hs 6 (by decide), hs 7 (by decide), hs 8 (by decide), hs 9 (by decide), hs 10 (by decide), hs 11 (by decide), hs 12 (by decide), hs 13 (by decide), hs 14 (by decide), hs 15 (by decide), hs 16 (by decide)]
    norm_num [denominator]
    linear_combination A280430Proof.recurrence k
