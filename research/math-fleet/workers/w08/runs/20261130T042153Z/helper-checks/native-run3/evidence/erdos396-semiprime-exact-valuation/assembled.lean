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
Exact local carry classification for sufficiently large semiprime factors.

The checked BoundaryCarry prefix is reused once. The new theorem gives both
valuations and their exact payment criterion when 4*c^2 < p < q < 2*c*p.
It supplies no simultaneous endpoint or complete-window existence theorem.
-/

namespace Research.Erdos396.SemiprimeExactValuation

open Research.Erdos396.BoundaryCarry

private theorem low_digit_valuation {p b : ℕ} (hp : p.Prime) (hb : b < p) :
    b.centralBinom.factorization p = (2 * b) / p := by
  have hquot : (2 * b) / p < 2 :=
    (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
  have hquotp : (2 * b) / p < p := hquot.trans_le hp.two_le
  have hbzero : b.factorial.factorization p = 0 :=
    Nat.factorization_factorial_eq_zero_of_lt hb
  have hquotzero : ((2 * b) / p).factorial.factorization p = 0 :=
    Nat.factorization_factorial_eq_zero_of_lt hquotp
  have hfactorial := factorial_valuation_div hp (2 * b)
  rw [hquotzero, Nat.zero_add] at hfactorial
  have h := centralBinom_factorization_identity p b
  rw [hbzero, Nat.mul_zero, Nat.add_zero, hfactorial] at h
  exact h

private theorem shifted_cofactor_valuation {p Q j : ℕ} (hp : p.Prime)
    (hj : 2 * j < p) (hhigh : 2 * (Q / p) + 1 < p) :
    (p * Q + j).centralBinom.factorization p = (2 * (Q % p)) / p := by
  have hjp : j < p := by omega
  have hjzero : j.centralBinom.factorization p = 0 := by
    rw [low_digit_valuation hp hjp, Nat.div_eq_of_lt hj]
  have hjdiv : (2 * j) / p = 0 := Nat.div_eq_of_lt hj
  have hrem : Q % p < p := Nat.mod_lt Q hp.pos
  have hquot : Q / p < p := by omega
  have hquotzero : (Q / p).centralBinom.factorization p = 0 := by
    rw [low_digit_valuation hp hquot,
      Nat.div_eq_of_lt (by omega : 2 * (Q / p) < p)]
  have hcorrection : (2 * (Q / p) + 1).factorization p = 0 :=
    Nat.factorization_eq_zero_of_lt hhigh
  have hdecomp : p ^ 1 * (Q / p) + Q % p = Q := by
    simpa only [pow_one] using Nat.div_add_mod Q p
  have hQblock := centralBinom_block_valuation (p := p) (e := 1)
    (q := Q / p) (j := Q % p) hp (by simpa only [pow_one] using hrem)
  rw [hdecomp, low_digit_valuation hp hrem, hquotzero, hcorrection] at hQblock
  have hQ : Q.centralBinom.factorization p = (2 * (Q % p)) / p := by
    simpa only [Nat.mul_zero, Nat.add_zero] using hQblock
  have hN := centralBinom_block_valuation (p := p) (e := 1)
    (q := Q) (j := j) hp (by simpa only [pow_one] using hjp)
  simpa only [pow_one, hjzero, hQ, hjdiv, Nat.zero_add, Nat.zero_mul,
    Nat.add_zero] using hN

/-- Inside the necessary ratio range, sufficiently large component primes have
exactly the two cofactor-residue carry tests, with no higher-digit contribution. -/
theorem pair_classification {c p q : ℕ} (hc : 1 ≤ c)
    (hp : p.Prime) (hq : q.Prime) (hlarge : 4 * c ^ 2 < p)
    (hpq : p < q) (hratio : q < 2 * c * p) :
    (c * p * q + (c - 1)).centralBinom.factorization p =
        (2 * ((c * q) % p)) / p ∧
    (c * p * q + (c - 1)).centralBinom.factorization q =
        (2 * ((c * p) % q)) / q ∧
    ((1 ≤ (c * p * q + (c - 1)).centralBinom.factorization p ∧
      1 ≤ (c * p * q + (c - 1)).centralBinom.factorization q) ↔
      (p ≤ 2 * ((c * q) % p) ∧ q ≤ 2 * ((c * p) % q))) := by
  have hpred : c - 1 + 1 = c := by omega
  have hcsquare : c ≤ c ^ 2 := by
    simpa only [mul_one, pow_two] using Nat.mul_le_mul_left c hc
  have hjp : 2 * (c - 1) < p := by omega
  have hjq : 2 * (c - 1) < q := hjp.trans hpq
  have hprod : c * q < (2 * c ^ 2) * p := by
    calc
      c * q < c * (2 * c * p) := Nat.mul_lt_mul_of_pos_left hratio (by omega)
      _ = (2 * c ^ 2) * p := by ring
  have ha : (c * q) / p < 2 * c ^ 2 :=
    (Nat.div_lt_iff_lt_mul hp.pos).mpr hprod
  have hap : 2 * ((c * q) / p) + 1 < p := by omega
  have hd : (c * p) / q < c :=
    (Nat.div_lt_iff_lt_mul hq.pos).mpr
      (Nat.mul_lt_mul_of_pos_left hpq (by omega : 0 < c))
  have hdq : 2 * ((c * p) / q) + 1 < q := by omega
  have hvp : (c * p * q + (c - 1)).centralBinom.factorization p =
      (2 * ((c * q) % p)) / p := by
    rw [show c * p * q + (c - 1) = p * (c * q) + (c - 1) by ring]
    exact shifted_cofactor_valuation hp hjp hap
  have hvq : (c * p * q + (c - 1)).centralBinom.factorization q =
      (2 * ((c * p) % q)) / q := by
    rw [show c * p * q + (c - 1) = q * (c * p) + (c - 1) by ring]
    exact shifted_cofactor_valuation hq hjq hdq
  refine ⟨hvp, hvq, ?_⟩
  rw [hvp, hvq, Nat.le_div_iff_mul_le hp.pos, Nat.le_div_iff_mul_le hq.pos]
  simp only [one_mul]

end Research.Erdos396.SemiprimeExactValuation


namespace Research.Erdos396.SemiprimeExactValuation.Guards

theorem pair_classification : ∀ {c p q : ℕ}, 1 ≤ c →
    p.Prime → q.Prime → 4 * c ^ 2 < p → p < q → q < 2 * c * p →
    (c * p * q + (c - 1)).centralBinom.factorization p =
        (2 * ((c * q) % p)) / p ∧
    (c * p * q + (c - 1)).centralBinom.factorization q =
        (2 * ((c * p) % q)) / q ∧
    ((1 ≤ (c * p * q + (c - 1)).centralBinom.factorization p ∧
      1 ≤ (c * p * q + (c - 1)).centralBinom.factorization q) ↔
      (p ≤ 2 * ((c * q) % p) ∧ q ≤ 2 * ((c * p) % q))) :=
  _root_.Research.Erdos396.SemiprimeExactValuation.pair_classification

end Research.Erdos396.SemiprimeExactValuation.Guards


#print axioms _root_.Research.Erdos396.SemiprimeExactValuation.pair_classification
#print axioms _root_.Research.Erdos396.SemiprimeExactValuation.Guards.pair_classification
