namespace Research.Erdos396.GovernorTransfer.Guards


/-! Independent, root-qualified statement guards for the new helper extension. -/

theorem centralBinom_valuation_le_shift {p m j : ℕ} (hp : p.Prime) (hpm : p ∣ m) (hj : j < p) :
    m.centralBinom.factorization p ≤ (m + j).centralBinom.factorization p :=
  _root_.Research.Erdos396.GovernorTransfer.centralBinom_valuation_le_shift hp hpm hj

theorem governor_shift_prime_payment {p m j : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hgov : m ∣ m.centralBinom) (hj : j < p) :
    m.factorization p ≤ (m + j).centralBinom.factorization p :=
  _root_.Research.Erdos396.GovernorTransfer.governor_shift_prime_payment hp hm hgov hj

theorem residue_of_window_divisor {p n L j : ℕ} (hn : L ≤ n) (hLp : L ≤ p)
    (hj : j < L) (hd : p ∣ n - j) : n % p = j :=
  _root_.Research.Erdos396.GovernorTransfer.residue_of_window_divisor hn hLp hj hd

theorem governor_window_large_prime_payment {p n L : ℕ} (hp : p.Prime) (hn : L ≤ n) (hLp : L ≤ p)
    (hgov : ∀ j : ℕ, j < L → (n - j) ∣ (n - j).centralBinom) :
    (n.descFactorial L).factorization p ≤ n.centralBinom.factorization p :=
  _root_.Research.Erdos396.GovernorTransfer.governor_window_large_prime_payment hp hn hLp hgov

theorem governor_window_dvd_of_small_prime_payment {n L : ℕ} (hn : L ≤ n)
    (hgov : ∀ j : ℕ, j < L → (n - j) ∣ (n - j).centralBinom)
    (hsmall : ∀ p : ℕ, p.Prime → p < L →
      (n.descFactorial L).factorization p ≤ n.centralBinom.factorization p) :
    n.descFactorial L ∣ n.centralBinom :=
  _root_.Research.Erdos396.GovernorTransfer.governor_window_dvd_of_small_prime_payment
    hn hgov hsmall


end Research.Erdos396.GovernorTransfer.Guards
