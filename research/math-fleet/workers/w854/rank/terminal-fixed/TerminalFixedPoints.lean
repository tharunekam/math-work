import Mathlib.NumberTheory.PrimeCounting

/-!
# Exact terminal values for the four accepted A247824 forward trajectories

The existing trajectory proofs supply the lower bounds and last strict prime ranks.
All 88 integers in the four remaining intervals have explicit proper divisors.
The monotone map therefore fixes each terminal value, which gives the reverse
inequality for every iterate starting at one.

The map is from @Wrosoly's registered reduction of Khai-Hoan Nguyen-Dang's
counterexample to Zhi-Wei Sun's conjecture. The previously checked rank
certificates use the segmented sieve of @tushargupta-hy.
-/

namespace W854.ExactTerminal

/-- The forward map in the upstream statement. -/
def step (k a : ℕ) : ℕ :=
  max a (min 1748116320732 (Nat.primeCounting' (k * (a + 1322164) - 20868473) + 1))

theorem step_mono (k : ℕ) : Monotone (step k) := by
  intro a b hab
  apply max_le_max hab
  apply min_le_min_left
  exact Nat.succ_le_succ (Nat.monotone_primeCounting'
    (Nat.sub_le_sub_right (Nat.mul_le_mul_left k (Nat.add_le_add_right hab 1322164)) 20868473))


/-- The entries are proper divisors of consecutive integers starting at `n`. -/
def properDivisors (n : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (1 < d ∧ d < n ∧ n % d = 0) && properDivisors (n + 1) ds

theorem no_new_primes {n : ℕ} {ds : List ℕ} (cert : properDivisors n ds = true) :
    Nat.primeCounting' (n + ds.length) = Nat.primeCounting' n := by
  induction ds generalizing n with
  | nil => simp
  | cons d ds ih =>
    simp only [properDivisors, Bool.and_eq_true, decide_eq_true_eq] at cert
    obtain ⟨⟨one_lt, lt_n, divides⟩, tail⟩ := cert
    have composite : ¬n.Prime := by
      intro prime
      rcases (Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero divides) with h | h <;> omega
    have same : Nat.primeCounting' (n + 1) = Nat.primeCounting' n := by
      change Nat.count Nat.Prime (n + 1) = Nat.count Nat.Prime n
      rw [Nat.count_succ, if_neg composite, Nat.add_zero]
    have suffix := ih (n := n + 1) tail
    change Nat.primeCounting' (n + (ds.length + 1)) = Nat.primeCounting' n
    rw [show n + (ds.length + 1) = (n + 1) + ds.length by omega]
    exact suffix.trans same

theorem at_most_fixed {k bound : ℕ} (start : 1 ≤ bound)
    (fixed : step k bound = bound) (m : ℕ) : (step k)^[m] 1 ≤ bound := by
  induction m with
  | zero => exact start
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (step_mono k ih).trans fixed.le

theorem fixed16 (rank : Nat.primeCounting' 30179287 = 1868321) : step 16 1868322 = 1868322 := by
  have gap := no_new_primes (n := 30179287) (ds := [163, 2, 3, 2, 3671, 2, 293, 2, 3, 2, 1301, 2, 1129, 2, 3, 2]) (by decide +kernel)
  change Nat.primeCounting' 30179303 = Nat.primeCounting' 30179287 at gap
  change max 1868322 (min 1748116320732 (Nat.primeCounting' 30179303 + 1)) = 1868322
  rw [gap, rank] <;> decide

theorem exact16 (rank : Nat.primeCounting' 30179287 = 1868321)
    (lower : 1868322 ≤ (step 16)^[850] 1) : (step 16)^[850] 1 = 1868322 :=
  le_antisymm (at_most_fixed (k := 16) (bound := 1868322) (by decide) (fixed16 rank) 850) lower

theorem fixed17 (rank : Nat.primeCounting' 94085425 = 5439830) : step 17 5439831 = 5439831 := by
  have gap := no_new_primes (n := 94085425) (ds := [5, 2, 3, 2, 17, 2, 11, 2, 3, 2, 5, 2, 71, 2, 3, 2, 53]) (by decide +kernel)
  change Nat.primeCounting' 94085442 = Nat.primeCounting' 94085425 at gap
  change max 5439831 (min 1748116320732 (Nat.primeCounting' 94085442 + 1)) = 5439831
  rw [gap, rank] <;> decide

theorem exact17 (rank : Nat.primeCounting' 94085425 = 5439830)
    (lower : 5439831 ≤ (step 17)^[850] 1) : (step 17)^[850] 1 = 5439831 :=
  le_antisymm (at_most_fixed (k := 17) (bound := 5439831) (by decide) (fixed17 rank) 850) lower

theorem fixed18 (rank : Nat.primeCounting' 237571549 = 13035616) : step 18 13035617 = 13035617 := by
  have gap := no_new_primes (n := 237571549) (ds := [17, 2, 3, 2, 8053, 2, 5, 2, 3, 2, 197, 2, 37, 2, 3, 2, 5, 2, 29, 2, 3, 2, 257, 2, 19, 2, 3, 2, 23, 2, 7, 2, 3, 2, 17, 2]) (by decide +kernel)
  change Nat.primeCounting' 237571585 = Nat.primeCounting' 237571549 at gap
  change max 13035617 (min 1748116320732 (Nat.primeCounting' 237571585 + 1)) = 13035617
  rw [gap, rank] <;> decide

theorem exact18 (rank : Nat.primeCounting' 237571549 = 13035616)
    (lower : 13035617 ≤ (step 18)^[850] 1) : (step 18)^[850] 1 = 13035617 :=
  le_antisymm (at_most_fixed (k := 18) (bound := 13035617) (by decide) (fixed18 rank) 850) lower

theorem fixed19 (rank : Nat.primeCounting' 590237533 = 30841310) : step 19 30841311 = 30841311 := by
  have gap := no_new_primes (n := 590237533) (ds := [113, 2, 3, 2, 709, 2, 7307, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 29]) (by decide +kernel)
  change Nat.primeCounting' 590237552 = Nat.primeCounting' 590237533 at gap
  change max 30841311 (min 1748116320732 (Nat.primeCounting' 590237552 + 1)) = 30841311
  rw [gap, rank] <;> decide

theorem exact19 (rank : Nat.primeCounting' 590237533 = 30841310)
    (lower : 30841311 ≤ (step 19)^[850] 1) : (step 19)^[850] 1 = 30841311 :=
  le_antisymm (at_most_fixed (k := 19) (bound := 30841311) (by decide) (fixed19 rank) 850) lower

end W854.ExactTerminal

#print axioms W854.ExactTerminal.exact16
#print axioms W854.ExactTerminal.exact17
#print axioms W854.ExactTerminal.exact18
#print axioms W854.ExactTerminal.exact19
