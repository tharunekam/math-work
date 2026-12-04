module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Tactic.Linarith

/-!
# A limitation of multiplicative descent for Erdos 647

For every multiplier `d >= 3`, an obstruction to the budget at a predecessor
need not remain an obstruction after multiplying both the predecessor and its
backward shift by `d`.  This remains true when the predecessor is coprime to
`d`.  The result concerns one proposed transfer step; it asserts neither a
witness nor a counterexample to the full Erdos 647 statement.
-/

@[expose] public section

namespace Erdos647Global

/-- An integer at least three has at most `d - 1` positive divisors, because
`d - 1` lies in the positive interval through `d` but does not divide `d`. -/
theorem card_divisors_le_pred {d : ℕ} (hd : 3 ≤ d) :
    d.divisors.card ≤ d - 1 := by
  have hmissing : d - 1 ∉ d.divisors := by
    intro hmem
    have hdiv := (Nat.mem_divisors.mp hmem).1
    have hone := Nat.dvd_sub hdiv (dvd_refl (d - 1))
    have hsub : d - (d - 1) = 1 := by omega
    rw [hsub] at hone
    have hle := Nat.le_of_dvd (show 0 < 1 by omega) hone
    omega
  have hmem : d - 1 ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsubset : d.divisors ⊆ (Finset.Icc 1 d).erase (d - 1) := by
    intro x hx
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hx, Nat.divisor_le hx⟩⟩
    intro heq
    apply hmissing
    simpa [heq] using hx
  have hcard := Finset.card_le_card hsubset
  rw [Finset.card_erase_of_mem hmem, Nat.card_Icc] at hcard
  omega

/-- Every multiplier at least three admits a coprime predecessor and a positive
shift whose strict divisor-count obstruction disappears under that scaling. -/
theorem coprime_obstruction_does_not_scale (d : ℕ) (hd : 3 ≤ d) :
    ∃ m k : ℕ, m.Coprime d ∧ 0 < k ∧
      k + 2 < m.divisors.card ∧ (d * m).divisors.card ≤ d * k + 2 := by
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (d + 1)
  have hdq : d < q := by omega
  have hcop : d.Coprime (q ^ (3 * d)) :=
    (Nat.coprime_of_lt_prime (by omega) hdq hprime).symm.pow_right _
  have hcard : (q ^ (3 * d)).divisors.card = 3 * d + 1 := by
    simp only [Nat.divisors_prime_pow hprime, Finset.card_map, Finset.card_range]
  refine ⟨q ^ (3 * d), 3 * d - 2, hcop.symm, by omega, ?_, ?_⟩
  · rw [hcard]
    omega
  · rw [hcop.card_divisors_mul, hcard]
    have hbound := Nat.mul_le_mul_right (3 * d + 1) (card_divisors_le_pred hd)
    have hdsub : d - 1 + 1 = d := by omega
    have hksub : 3 * d - 2 + 2 = 3 * d := by omega
    nlinarith

end Erdos647Global

#print axioms Erdos647Global.card_divisors_le_pred
#print axioms Erdos647Global.coprime_obstruction_does_not_scale
