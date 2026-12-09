import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Positivity
import ResidualEffectiveApplication
import ResidualClosedBound

namespace ResidualOddCore

open ResidualEffectiveBound

/-- Binary multiplicativity used in @bennybuoy's earlier qualitative proof,
PR #96889. Its arithmetic hypotheses and conclusion are preserved here. -/
private lemma splitCore (a c : ℕ) (ha : a ≠ 0) (hc : Odd c) :
    (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) =
      (1+2^a)*(∏ q ∈ c.primeFactors, (1+q^c.factorization q)) := by
  have hn : c ≠ 0 := by obtain ⟨d, hd⟩ := hc; omega
  have hd : ¬ 2 ∣ c := by obtain ⟨d, hd⟩ := hc; omega
  have hm : 2 ∉ c.primeFactors := fun h => hd (Nat.dvd_of_mem_primeFactors h)
  rw [Nat.primeFactors_mul (by positivity) hn, Nat.primeFactors_prime_pow ha Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert hm]
  simp only [Nat.factorization_mul (by positivity : (2:ℕ)^a ≠ 0) hn,
    Finsupp.add_apply, Nat.prime_two.factorization_pow,
    Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hd, add_zero]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  have hq2 : 2 ≠ q := fun e => hm (e ▸ hq)
  simp [Finsupp.single_eq_of_ne hq2.symm]

/-- Effective cutoff in the original unitary divisor equation for any fixed odd
core. This includes the separate exponent-zero and empty-support cases. -/
theorem odd_core_cutoff (a c M : ℕ) (hc : Odd c) (S : Finset ℕ) (hlen : S.card ≤ M)
    (bal : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p)) :
    2^a+1 ≤ 2*envelope M M (2*c) := by
  have hcpos : 0 < c := by obtain ⟨d, hd⟩ := hc; omega
  by_cases hzero : a = 0
  · subst a
    simp only [pow_zero, one_add_one_eq_two]
    cases M with
    | zero => simp only [envelope]; omega
    | succ k =>
      have hu := le_envelope (k+1) (k+1) (2*c) (by omega)
      omega
  obtain ⟨ps, hl, hd, hn⟩ := ResidualCardinality.list_realization S
  let D := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  have hD : 0 < D := by
    have pos (T : Finset ℕ) : 0 < ∏ q ∈ T, (1 + q ^ c.factorization q) := by
      induction T using Finset.induction_on with
      | empty => simp
      | insert q T hq ih =>
        rw [Finset.prod_insert hq]
        exact Nat.mul_pos (by omega) ih
    exact pos c.primeFactors
  apply sharp_parameter_bound M M (2*c) D (2*c) (2^a) ps hD
    (hl.trans_le hlen) (Nat.le_refl _) (Nat.le_refl _)
  rw [hd, hn]
  rw [splitCore a c hzero hc] at bal
  change (1+2^a)*D*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S, p) at bal
  calc
    _ = (1+2^a)*D*(∏ p ∈ S, (1+p)) := by rw [Nat.add_comm 1 (2^a)]; ac_rfl
    _ = _ := by rw [bal]; ac_rfl

/-- For positive M this is a division-free closed cutoff on the binary exponent. -/
theorem odd_core_closed (a c M : ℕ) (hc : Odd c) (S : Finset ℕ) (hlen : S.card ≤ M)
    (bal : (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p)) :
    M*(2^a+1) ≤ (4*M*c)^(2^M) := by
  have hb := odd_core_cutoff a c M hc S hlen bal
  calc
    _ ≤ M*(2*envelope M M (2*c)) := Nat.mul_le_mul_left M hb
    _ = 2*M*envelope M M (2*c) := by ac_rfl
    _ = _ := by
      have hbase : 2*M*(2*c) = 4*M*c := by
        change 2*M*(2*c) = (2*2)*M*c
        ac_rfl
      rw [scaled_envelope, hbase]

end ResidualOddCore
