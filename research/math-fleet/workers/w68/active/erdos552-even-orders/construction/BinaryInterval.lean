import BinaryColumns
import BinaryOrder
import BinaryBands
import BinaryResidues
import OrderAddition

/-! Consequences of the characteristic-two construction for exact graph orders. -/

namespace W68BinaryInterval

open W68RegularOrder

/-- All orders in the binary construction's consecutive interval are realized
by actual regular graphs on `Fin n` without a non-induced four-cycle. -/
theorem binary_interval (m k n : ℕ) (hk : 2 ≤ k) (hroom : k + 2 ≤ 2 ^ m)
    (heven : k % 2 = 0) (hlo : k * 2 ^ m ≤ n) (hhi : n ≤ (2 ^ m) ^ 2) :
    HasOrder k n := by
  exact W68BinaryOrder.binary_interval_of_tiles W68BinaryColumns.realized_tile
    m k n hk hroom heven hlo hhi

/-- At every positive loss there are arbitrarily high even degrees for which
the entire registered interval is covered. -/
theorem covered_bands (c K : ℕ) (hc : 1 ≤ c) :
    ∃ k : ℕ, K ≤ k ∧ k % 2 = 0 ∧ ∀ n : ℕ,
      (k + c + 1) ^ 2 ≤ n → n < (k + c + 3) ^ 2 → HasOrder k n :=
  W68BinaryBands.arbitrarily_large_covered_bands HasOrder binary_interval c K hc

/-- With the stated loss, arbitrarily high covered bands occur in each
specified even arithmetic progression. -/
theorem covered_progression (M a c K : ℕ) (hM : 0 < M) (hc : 2 * M ≤ c) :
    ∃ j : ℕ, K ≤ 2 * a + 2 * M * j ∧ ∀ n : ℕ,
      (2 * a + 2 * M * j + c + 1) ^ 2 ≤ n →
      n < (2 * a + 2 * M * j + c + 3) ^ 2 → HasOrder (2 * a + 2 * M * j) n :=
  W68BinaryResidues.covered_in_every_even_progression HasOrder binary_interval M a c K hM hc

private theorem dyadic_bracket (a : ℕ) (ha : 0 < a) :
    ∃ m : ℕ, a ≤ 2 ^ m ∧ 2 ^ m < 2 * a := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases zero : a = 0
    · subst a
      exact ⟨0, by decide, by decide⟩
    obtain ⟨m, low, high⟩ := ih (by omega)
    by_cases enough : a + 1 ≤ 2 ^ m
    · exact ⟨m, enough, by omega⟩
    · refine ⟨m + 1, ?_, ?_⟩ <;> rw [pow_succ] <;> omega

/-- A uniform explicit quadratic bound on the order above which every
even degree is attained. Disjoint union closes the tail from one binary rectangle. -/
theorem all_orders_above_four_square (k n : ℕ) (hk : 2 ≤ k) (even : k % 2 = 0)
    (large : 4 * k ^ 2 ≤ n) : HasOrder k n := by
  obtain ⟨m, lower, upper⟩ := dyadic_bracket (2 * k) (by omega)
  let q := 2 ^ m
  have qlo : 2 * k ≤ q := lower
  have qhi : q < 4 * k := by dsimp [q]; omega
  have dpos : 0 < k * q := Nat.mul_pos (by omega) (by omega)
  have band : ∀ N, k * q ≤ N → N < 2 * (k * q) → HasOrder k N := by
    intro N lo hi
    have high : N ≤ q ^ 2 := by
      calc
        N ≤ 2 * (k * q) := Nat.le_of_lt hi
        _ = (2 * k) * q := (Nat.mul_assoc _ _ _).symm
        _ ≤ q * q := Nat.mul_le_mul_right q qlo
        _ = q ^ 2 := (pow_two q).symm
    exact binary_interval m k N hk (show k + 2 ≤ q by omega) even lo high
  have threshold : k * q ≤ n := by
    have h := Nat.mul_le_mul_left k (Nat.le_of_lt qhi)
    nlinarith
  exact hasOrder_of_band dpos band n threshold

end W68BinaryInterval
