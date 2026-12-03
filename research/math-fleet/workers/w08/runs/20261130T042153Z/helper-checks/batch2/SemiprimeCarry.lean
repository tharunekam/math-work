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
A complete local sufficient condition for paying both primes in a normalized
semiprime window term. The checked BoundaryCarry source preceding this block is
reused byte for byte. Its declarations are dependencies, not additional newly
selected claims. This file makes no simultaneous-endpoint existence claim.
-/

namespace Research.Erdos396.SemiprimeCarry

open Research.Erdos396.BoundaryCarry

private theorem positive_of_units_carry {p n : ℕ} (hp : p.Prime)
    (hcarry : p ≤ 2 * (n % p)) :
    1 ≤ n.centralBinom.factorization p := by
  let r := n % p
  have hr : r < p := Nat.mod_lt n hp.pos
  have hlo : p ≤ 2 * r := hcarry
  have hquot_lo : 1 ≤ (2 * r) / p :=
    (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa only [one_mul] using hlo)
  have hquot_hi : (2 * r) / p < 2 :=
    (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
  have hquot : (2 * r) / p = 1 := by omega
  have hfactorial : (2 * r).factorial.factorization p = 1 := by
    rw [factorial_valuation_div hp (2 * r), hquot]
    simp
  have hfactorial_zero : r.factorial.factorization p = 0 :=
    Nat.factorization_factorial_eq_zero_of_lt hr
  have hrval : r.centralBinom.factorization p = 1 := by
    have h := centralBinom_factorization_identity p r
    rw [hfactorial_zero, hfactorial] at h
    omega
  have hdecomp : p ^ 1 * (n / p) + r = n := by
    simpa only [pow_one, r] using Nat.div_add_mod n p
  have h := centralBinom_block_valuation (p := p) (e := 1) (q := n / p)
    (j := r) hp (by simpa only [pow_one] using hr)
  rw [hdecomp, hrval] at h
  omega

private theorem positive_of_cofactor {p q j : ℕ} (hp : p.Prime)
    (hj : j < p) (hpaid : 1 ≤ q.centralBinom.factorization p) :
    1 ≤ (p * q + j).centralBinom.factorization p := by
  have h := centralBinom_block_valuation (p := p) (e := 1) (q := q)
    (j := j) hp (by simpa only [pow_one] using hj)
  simp only [pow_one] at h
  omega

private theorem pair_payment_of_residues {c p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hcp : c < p) (hcq : c < q)
    (hp_residue : p ≤ 2 * ((c * q) % p))
    (hq_residue : q ≤ 2 * ((c * p) % q)) :
    1 ≤ (c * p * q + (c - 1)).centralBinom.factorization p ∧
    1 ≤ (c * p * q + (c - 1)).centralBinom.factorization q := by
  constructor
  · have hn : c * p * q + (c - 1) = p * (c * q) + (c - 1) := by ring
    rw [hn]
    exact positive_of_cofactor hp (by omega)
      (positive_of_units_carry hp hp_residue)
  · have hn : c * p * q + (c - 1) = q * (c * p) + (c - 1) := by ring
    rw [hn]
    exact positive_of_cofactor hq (by omega)
      (positive_of_units_carry hq hq_residue)

/-- The coefficient-dependent semiprime corridor pays both prime factors.
The hypotheses are equivalent to 1+1/(2c) < q/p < 1+1/(2c-1), expressed
without rational division. No bound p > 2(c-1) is required. -/
theorem balanced_pair_payment {c p q : ℕ}
    (hc : 1 ≤ c) (hp : p.Prime) (hq : q.Prime)
    (hcp : c < p) (hpq : p < q)
    (hlower : (2 * c - 1) * (q - p) < p)
    (hupper : p < 2 * c * (q - p)) :
    1 ≤ (c * p * q + (c - 1)).centralBinom.factorization p ∧
    1 ≤ (c * p * q + (c - 1)).centralBinom.factorization q := by
  let t := q - p
  have htpos : 0 < t := by dsimp [t]; omega
  have hqeq : q = p + t := by dsimp [t]; omega
  have hlower' : (2 * c - 1) * t < p := hlower
  have hupper' : p < 2 * c * t := hupper
  have hct : c * t < p :=
    lt_of_le_of_lt
      (Nat.mul_le_mul_right t (by omega : c ≤ 2 * c - 1)) hlower'
  have hctpos : 0 < c * t := Nat.mul_pos (by omega) htpos
  have hdecomp_p : c * q = p * c + c * t := by rw [hqeq]; ring
  have hzero_p : (p * c) % p = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right p c)
  have hmod_p : (c * q) % p = c * t := by
    rw [hdecomp_p, Nat.add_mod, hzero_p, Nat.zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt hct]
  have hp_residue : p ≤ 2 * ((c * q) % p) := by
    rw [hmod_p]
    nlinarith only [hupper']
  have hctq : c * t < q := hct.trans hpq
  have hrem : q - c * t + c * t = q :=
    Nat.sub_add_cancel (Nat.le_of_lt hctq)
  have hrem_lt : q - c * t < q := by omega
  have htwoc : (2 * c - 1) * t + t = 2 * (c * t) := by
    calc
      (2 * c - 1) * t + t = (2 * c - 1 + 1) * t := by ring
      _ = (2 * c) * t := by rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * c)]
      _ = 2 * (c * t) := by ring
  have htworem : q ≤ 2 * (q - c * t) := by omega
  have hquot_q : q * (c - 1) + q = c * q := by
    calc
      q * (c - 1) + q = q * (c - 1 + 1) := by ring
      _ = q * c := by rw [Nat.sub_add_cancel hc]
      _ = c * q := by ring
  have hmul : c * q = c * p + c * t := by rw [hqeq]; ring
  have hdecomp_q : c * p = q * (c - 1) + (q - c * t) := by omega
  have hzero_q : (q * (c - 1)) % q = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right q (c - 1))
  have hmod_q : (c * p) % q = q - c * t := by
    rw [hdecomp_q, Nat.add_mod, hzero_q, Nat.zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt hrem_lt]
  have hq_residue : q ≤ 2 * ((c * p) % q) := by
    rw [hmod_q]
    exact htworem
  exact pair_payment_of_residues hp hq hcp (hcp.trans hpq) hp_residue hq_residue

end Research.Erdos396.SemiprimeCarry
