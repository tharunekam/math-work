
/-!
New complementary research extension: transfer governor payment to a window.
The checked BoundaryCarry prefix is reused byte-for-byte. These new declarations
are not yet compiled and do not supply an endpoint or solve Erdős 396.
-/

namespace Research.Erdos396.GovernorTransfer

open Research.Erdos396.BoundaryCarry
open scoped BigOperators

/-- A shift below p cannot destroy the p-carries of a multiple of p. -/
theorem centralBinom_valuation_le_shift {p m j : ℕ}
    (hp : p.Prime) (hpm : p ∣ m) (hj : j < p) :
    m.centralBinom.factorization p ≤ (m + j).centralBinom.factorization p := by
  obtain ⟨q, rfl⟩ := hpm
  have hzero := centralBinom_block_valuation (p := p) (e := 1)
    (q := q) (j := 0) hp (by simpa using hp.pos)
  have hshift := centralBinom_block_valuation (p := p) (e := 1)
    (q := q) (j := j) hp (by simpa using hj)
  simp only [pow_one] at hshift
  simp at hzero
  omega

/-- If m divides its own central binomial coefficient, every prime above the
shift remains paid at the shifted endpoint. -/
theorem governor_shift_prime_payment {p m j : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hgov : m ∣ m.centralBinom) (hj : j < p) :
    m.factorization p ≤ (m + j).centralBinom.factorization p := by
  by_cases hpm : p ∣ m
  · have hv : m.factorization ≤ m.centralBinom.factorization :=
      (Nat.factorization_le_iff_dvd (by omega) (Nat.centralBinom_ne_zero m)).mpr hgov
    exact (Finsupp.le_def.mp hv p).trans (centralBinom_valuation_le_shift hp hpm hj)
  · rw [Nat.factorization_eq_zero_of_not_dvd hpm]
    exact Nat.zero_le _

/-- A divisible window term identifies the endpoint residue modulo a prime
larger than the window; hence no second distinct window term can be divisible. -/
theorem residue_of_window_divisor {p n L j : ℕ}
    (hn : L ≤ n) (hLp : L ≤ p) (hj : j < L) (hd : p ∣ n - j) :
    n % p = j := by
  have hjn : j ≤ n := by omega
  have hjp : j < p := by omega
  calc
    n % p = ((n - j) + j) % p := by rw [Nat.sub_add_cancel hjn]
    _ = j := by simp only [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add,
      Nat.mod_eq_of_lt hjp]

/-- A consecutive governor run pays the entire window at every prime at least
the window length, because at most one factor contributes to that prime. -/
theorem governor_window_large_prime_payment {p n L : ℕ}
    (hp : p.Prime) (hn : L ≤ n) (hLp : L ≤ p)
    (hgov : ∀ j : ℕ, j < L → (n - j) ∣ (n - j).centralBinom) :
    (n.descFactorial L).factorization p ≤ n.centralBinom.factorization p := by
  classical
  have hnonzero : ∀ j ∈ Finset.range L, n - j ≠ 0 := by
    intro j hj
    have := Finset.mem_range.mp hj
    omega
  rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply hnonzero]
  by_cases hex : ∃ j ∈ Finset.range L, p ∣ n - j
  · obtain ⟨j, hj, hd⟩ := hex
    have hjL := Finset.mem_range.mp hj
    have hrest : ∀ i ∈ Finset.range L, i ≠ j → (n - i).factorization p = 0 := by
      intro i hi hij
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdi
      have hnj := residue_of_window_divisor hn hLp hjL hd
      have hni := residue_of_window_divisor hn hLp (Finset.mem_range.mp hi) hdi
      exact hij (hni.symm.trans hnj)
    rw [Finset.sum_eq_single j hrest (by intro hnot; exact (hnot hj).elim)]
    have hpay := governor_shift_prime_payment hp (show 0 < n - j by omega)
      (hgov j hjL) (show j < p by omega)
    simpa only [Nat.sub_add_cancel (show j ≤ n by omega)] using hpay
  · have hz : ∑ j ∈ Finset.range L, (n - j).factorization p = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      exact hex ⟨j, hj, hd⟩
    rw [hz]
    exact Nat.zero_le _

/-- After the governor-run condition, only the finitely many primes below the
window length require a separate payment argument. This constructs no run. -/
theorem governor_window_dvd_of_small_prime_payment {n L : ℕ}
    (hn : L ≤ n)
    (hgov : ∀ j : ℕ, j < L → (n - j) ∣ (n - j).centralBinom)
    (hsmall : ∀ p : ℕ, p.Prime → p < L →
      (n.descFactorial L).factorization p ≤ n.centralBinom.factorization p) :
    n.descFactorial L ∣ n.centralBinom := by
  have hnonzero : n.descFactorial L ≠ 0 := by
    rw [Nat.descFactorial_eq_prod_range]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have := Finset.mem_range.mp hj
    omega
  apply (Nat.factorization_le_iff_dvd hnonzero (Nat.centralBinom_ne_zero n)).mp
  apply Finsupp.le_def.mpr
  intro p
  by_cases hp : p.Prime
  · by_cases hpl : p < L
    · exact hsmall p hp hpl
    · exact governor_window_large_prime_payment hp hn (by omega) hgov
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

end Research.Erdos396.GovernorTransfer
