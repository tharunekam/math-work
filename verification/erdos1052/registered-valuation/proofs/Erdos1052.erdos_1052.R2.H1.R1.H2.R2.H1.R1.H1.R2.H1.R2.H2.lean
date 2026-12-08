import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R2_H1_R2

-- Credit: @tharunekam

namespace UnitaryValuationBudget

private theorem binary_sum {n : ℕ} (positive : 0 < n)
    (balance : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n) :
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 := by
  let f := fun q : ℕ => 1 + q ^ n.factorization q
  have total := congrArg (fun m : ℕ => m.factorization 2) balance
  change (∏ p ∈ n.primeFactors, f p).factorization 2 = (2 * n).factorization 2 at total
  rw [Nat.factorization_prod_apply (fun q _ => by dsimp [f]; omega),
    Nat.factorization_mul (by decide : 2 ≠ 0) positive.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, Nat.add_comm] at total
  change ∑ p ∈ n.primeFactors.erase 2, (f p).factorization 2 = n.factorization 2 + 1
  by_cases member : 2 ∈ n.primeFactors
  · have exponent := Nat.prime_two.factorization_pos_of_dvd positive.ne'
      (Nat.dvd_of_mem_primeFactors member)
    have even : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 exponent.ne'
    have odd : ¬ 2 ∣ f 2 := by
      dsimp only [f]
      exact fun bad => (by decide : ¬2 ∣ 1) ((Nat.dvd_add_iff_left even).mpr bad)
    have zero := Nat.factorization_eq_zero_of_not_dvd odd
    rw [← Finset.sum_erase_add _ _ member, zero, Nat.add_zero] at total
    exact total
  · simpa only [Finset.erase_eq_of_notMem member] using total

private theorem odd_supplier_count {n ℓ : ℕ} (positive : 0 < n) (prime : ℓ.Prime) (odd : ℓ ≠ 2)
    (balance : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n) :
    (n.primeFactors.filter (fun p => p ^ n.factorization p % ℓ = ℓ - 1)).card ≤
      n.factorization ℓ := by
  let S := n.primeFactors.filter (fun p => p ^ n.factorization p % ℓ = ℓ - 1)
  let f := fun q : ℕ => 1 + q ^ n.factorization q
  change S.card ≤ n.factorization ℓ
  have contribution (p : ℕ) (member : p ∈ S) : ℓ ∣ f p := by
    have residue := (Finset.mem_filter.mp member).2
    have small : ℓ - 1 < ℓ := Nat.sub_lt prime.pos (by decide)
    have h : p ^ n.factorization p ≡ ℓ - 1 [MOD ℓ] := by
      change p ^ n.factorization p % ℓ = (ℓ - 1) % ℓ
      rwa [Nat.mod_eq_of_lt small]
    have exactSum : 1 + (ℓ - 1) = ℓ := by omega
    exact ((h.add_left 1).dvd_iff dvd_rfl).mpr (by rw [exactSum])
  have fromSet : ℓ ^ S.card ∣ ∏ p ∈ S, f p := by
    simpa using Finset.prod_dvd_prod_of_dvd (fun _ => ℓ) f contribution
  have fromAll : ℓ ^ S.card ∣ 2 * n := by
    rw [← balance]
    exact fromSet.trans (Finset.prod_dvd_prod_of_subset S n.primeFactors f (Finset.filter_subset ..))
  have coprime := (Nat.coprime_primes prime Nat.prime_two).mpr odd
  exact (prime.pow_dvd_iff_le_factorization positive.ne').mp
    ((coprime.pow_left _).dvd_of_dvd_mul_left fromAll)

end UnitaryValuationBudget

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R2_H1_R2.H2 := by
  intro n positive balance
  exact ⟨UnitaryValuationBudget.binary_sum positive balance,
    fun _ prime odd => UnitaryValuationBudget.odd_supplier_count positive prime odd balance⟩
