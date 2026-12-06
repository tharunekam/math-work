module
public import W844OriginalFifthHypotheses
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section


/-! The upper part of the A247824 squarefree sieve has only prime operands.
This identifies both signs on the actual interval of Möbius coefficients. -/

namespace W844.PrimeOperands
open Finset ArithmeticFunction

theorem prime_and_sign {n p : ℕ} (nontrivial : 1 < n) (short : n < (p+1)^2)
    (rough : ∀ q ∈ n.primeFactors, p < q) :
    n.Prime ∧ moebius n = -1 := by
  have prime : n.Prime := by
    by_contra composite
    have hm := Nat.minFac_prime (show n ≠ 1 by omega)
    have mem := hm.mem_primeFactors (Nat.minFac_dvd n) (show n ≠ 0 by omega)
    have large : p + 1 ≤ n.minFac := rough n.minFac mem
    have lower := Nat.pow_le_pow_left large 2
    have upper := Nat.minFac_sq_le_self (show 0 < n by omega) composite
    omega
  exact ⟨prime, moebius_apply_prime prime⟩

theorem positive_empty (p a b : ℕ) (a_large : 1 < a) (short : b ≤ (p+1)^2) :
    ((Ico a b).filter (fun n => (Squarefree n ∧ moebius n = 1) ∧
      ∀ q ∈ n.primeFactors, p < q)) = ∅ := by
  ext n
  constructor
  · intro member
    obtain ⟨range, ⟨_, sign⟩, rough⟩ := mem_filter.mp member
    obtain ⟨low, high⟩ := mem_Ico.mp range
    have opposite := (prime_and_sign (a_large.trans_le low) (high.trans_le short) rough).2
    exfalso
    omega
  · intro member
    simp at member

theorem negative_primes (p a b : ℕ) (a_large : 1 < a) (short : b ≤ (p+1)^2) :
    ((Ico a b).filter (fun n => (Squarefree n ∧ moebius n = -1) ∧
      ∀ q ∈ n.primeFactors, p < q)) =
    (Ico a b).filter (fun n => n.Prime ∧ p < n) := by
  ext n
  constructor
  · intro member
    obtain ⟨range, _, rough⟩ := mem_filter.mp member
    obtain ⟨low, high⟩ := mem_Ico.mp range
    have prime := (prime_and_sign (a_large.trans_le low) (high.trans_le short) rough).1
    exact mem_filter.mpr ⟨range, prime, rough n prime.mem_primeFactors_self⟩
  · intro member
    obtain ⟨range, prime, bigger⟩ := mem_filter.mp member
    refine mem_filter.mpr ⟨range, ⟨prime.squarefree, moebius_apply_prime prime⟩, ?_⟩
    intro q hq
    have factor := Nat.mem_primeFactors.mp hq
    rcases (Nat.dvd_prime prime).mp factor.2.1 with one | same
    · exact (factor.1.ne_one one).elim
    · simpa only [same] using bigger

/-- The complete negative coefficient on this range is a difference of two
strict prime counts. The left endpoint is also clipped by the base prime. -/
theorem negative_count (p a b : ℕ) (a_large : 1 < a) (short : b ≤ (p+1)^2)
    (within : max a (p+1) ≤ b) :
    ((Ico a b).filter (fun n => (Squarefree n ∧ moebius n = -1) ∧
      ∀ q ∈ n.primeFactors, p < q)).card =
    Nat.primeCounting' b - Nat.primeCounting' (max a (p+1)) := by
  rw [negative_primes p a b a_large short]
  have sub : (max a (p+1)).primesBelow ⊆ b.primesBelow := by
    intro n lower
    simp only [Nat.primesBelow_eq_filter_range, mem_filter, mem_range] at lower ⊢
    exact ⟨lower.1.trans_le within, lower.2⟩
  have sets : (Ico a b).filter (fun n => n.Prime ∧ p < n) =
      b.primesBelow \ (max a (p+1)).primesBelow := by
    ext n
    simp only [Nat.primesBelow_eq_filter_range, mem_filter, mem_range, mem_sdiff, mem_Ico]
    by_cases hp : n.Prime <;> simp [hp] <;> omega
  rw [sets, card_sdiff_of_subset sub, Nat.primesBelow_card_eq_primeCounting',
    Nat.primesBelow_card_eq_primeCounting']

end W844.PrimeOperands

#print axioms W844.PrimeOperands.positive_empty
#print axioms W844.PrimeOperands.negative_primes
#print axioms W844.PrimeOperands.negative_count
