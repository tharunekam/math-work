import Mathlib

/-!
# Universal prime-power block valuation of a central binomial coefficient

Complementary finite research theorem. This file does not construct an endpoint
paying all prime divisors of a factorial window, and does not prove a catalog
parent. Existing w06 carry-helper source is neither imported nor modified.
-/

namespace Research.Erdos396.BoundaryCarry

/-- The one-digit Legendre recurrence, reused from Mathlib. -/
theorem factorial_valuation_div {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n.factorial.factorization p =
      (n/p).factorial.factorization p + n/p := by
  let : Fact p.Prime := ⟨hp⟩
  simp only [Nat.factorization_def _ hp]
  rw [← padicValNat_mul_div_factorial (p:=p) n,
    padicValNat_factorial_mul]

/-- A remainder below a prime-power block contributes its own factorial
valuation independently of the higher blocks. -/
theorem factorial_block_remainder {p : ℕ} (hp : p.Prime)
    (e q j : ℕ) (hj : j < p^e) :
    (p^e*q+j).factorial.factorization p =
      (p^e*q).factorial.factorization p + j.factorial.factorization p := by
  induction e generalizing q j with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst j
    simp
  | succ e ih =>
    have hjdiv : j/p < p^e := (Nat.div_lt_iff_lt_mul hp.pos).2 (by
      simpa only [pow_succ] using hj)
    have hdiv : (p^(e+1)*q+j)/p = p^e*q+j/p := by
      rw [pow_succ', Nat.mul_assoc, Nat.mul_add_div hp.pos]
    have hdiv0 : (p^(e+1)*q)/p = p^e*q := by
      rw [pow_succ', Nat.mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    rw [factorial_valuation_div hp (p^(e+1)*q+j),
      factorial_valuation_div hp (p^(e+1)*q), factorial_valuation_div hp j,
      hdiv, hdiv0, ih q (j/p) hjdiv]
    omega

/-- Scaling by a prime power separates the quotient valuation from a linear
block contribution. -/
theorem factorial_prime_power_mul {p : ℕ} (hp : p.Prime) (e q : ℕ) :
    (p^e*q).factorial.factorization p =
      q.factorial.factorization p + q*(p^e).factorial.factorization p := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hmul : p^(e+1)*q = p*(p^e*q) := by rw [pow_succ']; ring
    rw [hmul, Nat.factorization_factorial_mul hp, ih, pow_succ',
      Nat.factorization_factorial_mul hp]
    ring

/-- Complete factorial valuation decomposition across a prime-power boundary. -/
theorem factorial_block_valuation {p : ℕ} (hp : p.Prime)
    (e q j : ℕ) (hj : j < p^e) :
    (p^e*q+j).factorial.factorization p =
      j.factorial.factorization p + q.factorial.factorization p +
        q*(p^e).factorial.factorization p := by
  rw [factorial_block_remainder hp e q j hj, factorial_prime_power_mul hp e q]
  omega

/-! Integrated checked central-binomial and factorial increment identities. -/


theorem centralBinom_factorization_identity (p x : ℕ) :
    x.centralBinom.factorization p + 2 * x.factorial.factorization p =
      (2 * x).factorial.factorization p := by
  have hmul : x.centralBinom * x.factorial * x.factorial = (2 * x).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * x) (k := x) (by omega)
    simpa only [show 2 * x - x = x by omega] using h
  have hfac := congrArg (fun z : ℕ => z.factorization p) hmul
  rw [Nat.factorization_mul
      (mul_ne_zero (Nat.centralBinom_ne_zero x) (Nat.factorial_ne_zero x))
      (Nat.factorial_ne_zero x), Finsupp.add_apply,
    Nat.factorization_mul (Nat.centralBinom_ne_zero x) (Nat.factorial_ne_zero x),
    Finsupp.add_apply] at hfac
  omega

theorem factorial_small_carry (p q c : ℕ) (hc : c ≤ 1) :
    (2 * q + c).factorial.factorization p =
      (2 * q).factorial.factorization p + c * (2 * q + 1).factorization p := by
  have hc_cases : c = 0 ∨ c = 1 := by omega
  rcases hc_cases with rfl | rfl
  · simp
  · rw [Nat.factorial_succ,
      Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _), Finsupp.add_apply]
    omega


/-- The full prime-power block valuation identity, including an incoming carry.
All natural `e,q,j` are allowed subject only to `j < p^e`; in particular `e=0`,
`q=0`, and the prime `p=2` are included. -/
theorem centralBinom_block_valuation {p e q j : ℕ}
    (hp : p.Prime) (hj : j < p^e) :
    (p^e*q+j).centralBinom.factorization p =
      j.centralBinom.factorization p + q.centralBinom.factorization p +
      (2*j / p^e) * (2*q+1).factorization p := by
  let c := 2*j / p^e
  let r := 2*j % p^e
  have hP : 0 < p^e := pow_pos hp.pos e
  have hr : r < p^e := Nat.mod_lt _ hP
  have hc : c ≤ 1 := by
    have hlt : 2*j / p^e < 2 := (Nat.div_lt_iff_lt_mul hP).2 (by omega)
    dsimp [c]
    omega
  have htwoj : p^e*c+r = 2*j := Nat.div_add_mod _ _
  have htwon : 2*(p^e*q+j) = p^e*(2*q+c)+r := by nlinarith [htwoj]
  have hFc : c.factorial.factorization p = 0 :=
    Nat.factorization_factorial_eq_zero_of_lt (by have := hp.two_le; omega)
  have hFj2 := factorial_block_valuation hp e c r hr
  rw [htwoj, hFc] at hFj2
  have hFn2 := factorial_block_valuation hp e (2*q+c) r hr
  rw [← htwon, factorial_small_carry p q c hc] at hFn2
  have hFn := factorial_block_valuation hp e q j hj
  have hVn := centralBinom_factorization_identity p (p^e*q+j)
  have hVj := centralBinom_factorization_identity p j
  have hVq := centralBinom_factorization_identity p q
  change (p^e*q+j).centralBinom.factorization p =
    j.centralBinom.factorization p + q.centralBinom.factorization p +
      c*(2*q+1).factorization p
  nlinarith only [hFj2,hFn2,hFn,hVn,hVj,hVq]

end Research.Erdos396.BoundaryCarry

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


#print axioms _root_.Research.Erdos396.GovernorTransfer.centralBinom_valuation_le_shift
#print axioms _root_.Research.Erdos396.GovernorTransfer.Guards.centralBinom_valuation_le_shift
#print axioms _root_.Research.Erdos396.GovernorTransfer.governor_shift_prime_payment
#print axioms _root_.Research.Erdos396.GovernorTransfer.Guards.governor_shift_prime_payment
#print axioms _root_.Research.Erdos396.GovernorTransfer.residue_of_window_divisor
#print axioms _root_.Research.Erdos396.GovernorTransfer.Guards.residue_of_window_divisor
#print axioms _root_.Research.Erdos396.GovernorTransfer.governor_window_large_prime_payment
#print axioms _root_.Research.Erdos396.GovernorTransfer.Guards.governor_window_large_prime_payment
#print axioms _root_.Research.Erdos396.GovernorTransfer.governor_window_dvd_of_small_prime_payment
#print axioms _root_.Research.Erdos396.GovernorTransfer.Guards.governor_window_dvd_of_small_prime_payment
