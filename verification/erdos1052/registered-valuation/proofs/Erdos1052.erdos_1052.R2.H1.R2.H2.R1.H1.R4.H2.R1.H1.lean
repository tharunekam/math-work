import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H2_R1

-- Credit: @tharunekam. Unitary-divisor product identity from @ubuwaits and @adammcarter.
namespace SupplierValuation

/-- Euler reduction preserves whether an odd prime divides a supplier component. -/
private theorem actual_divisibility {q p e : ℕ} (hq : q.Prime) (hp : p.Prime)
    (different : q ≠ p) (reduced : p ∣ 1 + q ^ (e % (p - 1))) : p ∣ 1 + q ^ e := by
  have coprime := (Nat.coprime_primes hq hp).mpr different
  have congruence : q ^ e ≡ q ^ (e % p.totient) [MOD p] := calc
    q ^ e = q ^ (e % p.totient) * (q ^ p.totient) ^ (e / p.totient) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ q ^ (e % p.totient) * 1 ^ (e / p.totient) [MOD p] :=
      ((Nat.ModEq.pow_totient coprime).pow _).mul_left _
    _ = q ^ (e % p.totient) := by simp
  rw [Nat.totient_prime hp] at congruence
  exact ((congruence.add_left 1).dvd_iff dvd_rfl).mpr reduced

/-- Each distinct supplier contributes a factor of p to the unitary-divisor product. -/
private theorem count_le {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (p2 : p ≠ 2)
    (balance : (∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)) = 2 * n) :
    (n.primeFactors.filter (fun q => q ≠ p ∧
      p ∣ 1 + q ^ (n.factorization q % (p - 1)))).card ≤ n.factorization p := by
  let S := n.primeFactors.filter (fun q => q ≠ p ∧ p ∣ 1 + q ^ (n.factorization q % (p - 1)))
  let f := fun q : ℕ => 1 + q ^ n.factorization q
  change S.card ≤ n.factorization p
  have contribution (q : ℕ) (hq : q ∈ S) : p ∣ f q := by
    obtain ⟨member, different, reduced⟩ := Finset.mem_filter.mp hq
    exact actual_divisibility (Nat.prime_of_mem_primeFactors member) hp different reduced
  have fromS : p ^ S.card ∣ ∏ q ∈ S, f q := by
    simpa using Finset.prod_dvd_prod_of_dvd (fun _ => p) f contribution
  have fromAll : p ^ S.card ∣ 2*n := by
    rw [← balance]
    exact fromS.trans (Finset.prod_dvd_prod_of_subset S n.primeFactors f (Finset.filter_subset ..))
  have coprime := (Nat.coprime_primes hp Nat.prime_two).mpr p2
  exact (hp.pow_dvd_iff_le_factorization hn).mp ((coprime.pow_left _).dvd_of_dvd_mul_left fromAll)

end SupplierValuation

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H2_R1.H1 := by
  intro n p hn hp p2
  obtain ⟨positive, sum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod positive.ne'] at sum
  exact SupplierValuation.count_le positive.ne' hp p2 sum
