import CanonicalOrdinaryGap
import Mathlib.NumberTheory.PrimeCounting

namespace W388BitNumerical10070

/-- The product through a prime cutoff agrees with the catalogue's product
    indexed by the number of primes at that cutoff. -/
theorem kthPrimorial_count (x : Nat) :
    Erdos854.kthPrimorial (Nat.primeCounting x) = primorial x := by
  have mul_step (n : Nat) :
      primorial (n + 1) = primorial n * (if (n + 1).Prime then n + 1 else 1) := by
    simp only [primorial, Finset.prod_filter, Finset.prod_range_succ]
  induction x with
  | zero =>
    have initial : Nat.primeCounting 0 = 0 := by decide
    simp [initial, Erdos854.kthPrimorial]
  | succ x ih =>
    have count_step : Nat.primeCounting (x+1) =
        Nat.primeCounting x + (if (x+1).Prime then 1 else 0) :=
      Nat.count_succ Nat.Prime (x+1)
    rw [count_step, mul_step]
    by_cases hp : (x+1).Prime
    · rw [if_pos hp]
      have next : Nat.nth Nat.Prime (Nat.primeCounting x) = x+1 := Nat.nth_count hp
      simpa only [Erdos854.kthPrimorial, Finset.prod_range_succ, next] using
        congrArg (fun q => q * (x+1)) ih
    · simp only [if_neg hp, Nat.add_zero, Nat.mul_one, ih]

/-- The explicitly verified interval continues to supply an ordinary
    catalogue gap at every larger prime-count index. -/
theorem ordinary_gap_all_later {k : Nat} (later : Nat.primeCounting 105533 ≤ k) :
    760696 ∈ Erdos854.gapSet (Erdos854.kthPrimorial k) := by
  have two : Nat.primeCounting 2 = 1 := by decide
  have pos : 1 ≤ Nat.primeCounting 105533 := two ▸ Nat.monotone_primeCounting (by decide : 2 ≤ 105533)
  apply W388GapPersistence.primorial_gap_persists pos later
  rw [kthPrimorial_count]
  exact exact_ordinary_gap

/-- The same certificate bounds the actual maximum-gap function at every
    later index. -/
theorem maxGap_all_later {k : Nat} (later : Nat.primeCounting 105533 ≤ k) :
    760696 ≤ Erdos854.maxGap (Erdos854.kthPrimorial k) := by
  exact Finset.le_sup (f := id) (ordinary_gap_all_later later)

#print axioms kthPrimorial_count
#print axioms ordinary_gap_all_later
#print axioms maxGap_all_later

end W388BitNumerical10070
