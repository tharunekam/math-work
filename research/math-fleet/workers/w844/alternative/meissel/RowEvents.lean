import Mathlib

/-!
# Signed prefix events and the first nonempty rough rows

A signed prefix whose exclusive endpoint is q contributes on all earlier cells.
Sweeping the events in order makes the weight constant between consecutive
endpoints. The telescoping identity holds for any prefix functional.
-/

namespace W844.RowEvents

def total : List (ℕ × ℤ) → ℤ
  | [] => 0
  | (_, c) :: tail => c + total tail

def prefixSum (P : ℕ → ℤ) : List (ℕ × ℤ) → ℤ
  | [] => 0
  | (q, c) :: tail => c * P q + prefixSum P tail

def sweep (P : ℕ → ℤ) (start : ℕ) (active : ℤ) : List (ℕ × ℤ) → ℤ
  | [] => 0
  | (q, c) :: tail => active * (P q - P start) + sweep P q (active-c) tail

theorem sweep_correct (P : ℕ → ℤ) (events : List (ℕ × ℤ)) (start : ℕ) :
    sweep P start (total events) events = prefixSum P events - total events * P start := by
  induction events generalizing start with
  | nil => simp [total, prefixSum, sweep]
  | cons entry tail ih =>
    rcases entry with ⟨q, c⟩
    simp only [total, prefixSum, sweep]
    rw [show c + total tail - c = total tail by ring, ih]
    ring

theorem from_zero (P : ℕ → ℤ) (zero : P 0 = 0) (events : List (ℕ × ℤ)) :
    sweep P 0 (total events) events = prefixSum P events := by
  simp [sweep_correct, zero]

theorem two_factors_below_cut {x p d e threshold : ℕ} (pos : 0 < p)
    (hd : p ≤ d) (he : p ≤ e) (bound : x < threshold * (p*p*p)) :
    x / (p*d*e) < threshold := by
  apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos (Nat.mul_pos pos (pos.trans_le hd)) (pos.trans_le he))).2
  exact bound.trans_le (Nat.mul_le_mul_left threshold (Nat.mul_le_mul (Nat.mul_le_mul_left p hd) he))

/-- Determine every possible single later prime in this row directly from the quotient bounds. -/
theorem endpoint1_singles (d : ℕ) (pos : 0 < d) :
    ((11092009835083 / (1823*d) ≤ 3330466 ∧ 3283344 ≤ 11092009835083 / (1823*d)) ∧ Nat.Prime d) ↔
      d = 1831 ∨ d = 1847 := by
  have hden : 0 < 1823*d := Nat.mul_pos (by decide) pos
  have upper : 11092009835083 / (1823*d) ≤ 3330466 ↔ 1827 ≤ d := by
    rw [show 11092009835083 / (1823*d) ≤ 3330466 ↔ 11092009835083 / (1823*d) < 3330467 by omega,
      Nat.div_lt_iff_lt_mul hden]
    omega
  have lower : 3283344 ≤ 11092009835083 / (1823*d) ↔ d ≤ 1853 := by
    rw [Nat.le_div_iff_mul_le hden]
    omega
  have table : (Finset.Icc 1827 1853).filter Nat.Prime = {1831, 1847} := by decide +kernel
  have mem : d ∈ (Finset.Icc 1827 1853).filter Nat.Prime ↔ d = 1831 ∨ d = 1847 := by
    rw [table]
    simp
  rw [upper, lower]
  simpa only [Finset.mem_filter, Finset.mem_Icc] using mem

theorem endpoint1_products {d e : ℕ} (hd : 1823 ≤ d) (he : 1823 ≤ e) :
    11092009835083 / (1823*d*e) < 3283344 :=
  two_factors_below_cut (by decide) hd he (by decide +kernel)

/-- Determine every possible single later prime in this row directly from the quotient bounds. -/
theorem endpoint2_singles (d : ℕ) (pos : 0 < d) :
    ((30110134441897 / (2341*d) ≤ 5487270 ∧ 5475600 ≤ 30110134441897 / (2341*d)) ∧ Nat.Prime d) ↔
      d = 2347 := by
  have hden : 0 < 2341*d := Nat.mul_pos (by decide) pos
  have upper : 30110134441897 / (2341*d) ≤ 5487270 ↔ 2344 ≤ d := by
    rw [show 30110134441897 / (2341*d) ≤ 5487270 ↔ 30110134441897 / (2341*d) < 5487271 by omega,
      Nat.div_lt_iff_lt_mul hden]
    omega
  have lower : 5475600 ≤ 30110134441897 / (2341*d) ↔ d ≤ 2348 := by
    rw [Nat.le_div_iff_mul_le hden]
    omega
  have table : (Finset.Icc 2344 2348).filter Nat.Prime = {2347} := by decide +kernel
  have mem : d ∈ (Finset.Icc 2344 2348).filter Nat.Prime ↔ d = 2347 := by
    rw [table]
    simp
  rw [upper, lower]
  simpa only [Finset.mem_filter, Finset.mem_Icc] using mem

theorem endpoint2_products {d e : ℕ} (hd : 2341 ≤ d) (he : 2341 ≤ e) :
    30110134441897 / (2341*d*e) < 5475600 :=
  two_factors_below_cut (by decide) hd he (by decide +kernel)

#print axioms sweep_correct
#print axioms from_zero
#print axioms two_factors_below_cut
#print axioms endpoint1_singles
#print axioms endpoint1_products
#print axioms endpoint2_singles
#print axioms endpoint2_products

end W844.RowEvents
