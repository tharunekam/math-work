import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace Erdos647CrossShift

/-- Reproduce all divisor obstructions carried by one modulus while a chosen
    source shift attains exactly twice the divisor count of its fixed part. -/
theorem reproduce_divisor_certificates {i a c Q : ℕ} (ha : 0 < a) (hQ : Q ≠ 0)
    (hc : c.Coprime Q) (bound : ℕ) :
    ∃ n > bound, n ≡ i + a * c [MOD Q] ∧ (n - i).divisors.card = 2 * a.divisors.card ∧
      ∀ b < i + a * c, ∀ d ∣ Q, d ∣ i + a * c - b → d.divisors.card ≤ (n - b).divisors.card := by
  obtain ⟨p, hpbound, hp, hpc⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max (max bound c) a) hQ hc
  have hbound : bound < p := lt_of_le_of_lt ((le_max_left bound c).trans (le_max_left _ a)) hpbound
  have hcp : c < p := lt_of_le_of_lt ((le_max_right bound c).trans (le_max_left _ a)) hpbound
  have hap : a < p := lt_of_le_of_lt (le_max_right _ a) hpbound
  have hp_le : p ≤ a * p := calc
    p = 1 * p := by simp
    _ ≤ a * p := Nat.mul_le_mul_right p ha
  have hstart : i + a * c ≤ i + a * p := Nat.add_le_add_left (Nat.mul_le_mul_left a hcp.le) i
  have hres : i + a * p ≡ i + a * c [MOD Q] := (hpc.mul_left a).add_left i
  refine ⟨i + a * p, by omega, hres, ?_, ?_⟩
  · have hcop : a.Coprime p := (Nat.coprime_of_lt_prime (by omega) hap hp).symm
    have hcard : p.divisors.card = 2 := by
      rw [hp.divisors]
      simp [hp.ne_one, Ne.symm hp.ne_one]
    have heq : i + a * p - i = a * p := by omega
    rw [heq, hcop.card_divisors_mul, hcard, Nat.mul_comm]
  · intro b hb d hd hbase
    have hsub : i + a * p - b ≡ i + a * c - b [MOD Q] :=
      Nat.ModEq.sub_right (by omega) hb.le hres
    have hdiv := (hsub.dvd_iff hd).mpr hbase
    exact Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hdiv)

end Erdos647CrossShift

#print axioms Erdos647CrossShift.reproduce_divisor_certificates
