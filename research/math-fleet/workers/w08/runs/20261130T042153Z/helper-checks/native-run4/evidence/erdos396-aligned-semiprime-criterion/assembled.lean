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
The larger-prime boundary for a normalized semiprime term. The checked
BoundaryCarry prefix is reused unchanged. This is a necessary local condition,
not an endpoint existence theorem or a catalog-parent solution.
-/

namespace Research.Erdos396.SemiprimeRatioBoundary

open Research.Erdos396.BoundaryCarry

private theorem valuation_zero_of_double_lt {r n : ℕ} (hn : 2 * n < r) :
    n.centralBinom.factorization r = 0 := by
  have hlo : n.factorial.factorization r = 0 :=
    Nat.factorization_factorial_eq_zero_of_lt (by omega)
  have hhi : (2 * n).factorial.factorization r = 0 :=
    Nat.factorization_factorial_eq_zero_of_lt hn
  have h := centralBinom_factorization_identity r n
  rw [hlo, hhi] at h
  omega

private theorem block_zero_of_double_lt {r a j : ℕ} (hr : r.Prime)
    (ha : 2 * a < r) (hj : 2 * j < r) :
    (r * a + j).centralBinom.factorization r = 0 := by
  have hjr : j < r := by omega
  have hjzero : j.centralBinom.factorization r = 0 :=
    valuation_zero_of_double_lt hj
  have hazero : a.centralBinom.factorization r = 0 :=
    valuation_zero_of_double_lt ha
  have hquot : 2 * j / r = 0 := Nat.div_eq_of_lt hj
  have h := centralBinom_block_valuation (p := r) (e := 1) (q := a)
    (j := j) hr (by simpa only [pow_one] using hjr)
  simpa only [pow_one, hjzero, hazero, hquot, zero_add, zero_mul] using h

/-- If the larger prime reaches the ratio boundary, it receives no payment.
Consequently a positive valuation at that prime requires q < 2*c*p. -/
theorem larger_prime_zero_of_ratio {c p q : ℕ}
    (hc : 1 ≤ c) (hp : p.Prime) (hq : q.Prime)
    (hcp : c < p) (hpq : p < q) (hboundary : 2 * c * p ≤ q) :
    (c * p * q + (c - 1)).centralBinom.factorization q = 0 := by
  have hne : q ≠ 2 * c * p := by
    intro heq
    have hpdiv : p ∣ q := by
      rw [heq]
      exact Nat.dvd_mul_left p (2 * c)
    rcases (Nat.dvd_prime hq).mp hpdiv with hpone | hpeq
    · exact hp.ne_one hpone
    · omega
  have hstrict : 2 * c * p < q := by omega
  have hhigh : 2 * (c * p) < q := by
    simpa only [Nat.mul_assoc] using hstrict
  have hcmul : c ≤ c * p := by
    simpa only [mul_one] using
      (Nat.mul_le_mul_left c (show 1 ≤ p by omega))
  have hlow : 2 * (c - 1) < q := by omega
  have hn : c * p * q + (c - 1) = q * (c * p) + (c - 1) := by ring
  rw [hn]
  exact block_zero_of_double_lt hq hhigh hlow

end Research.Erdos396.SemiprimeRatioBoundary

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

/-!
# Prime-power alignment forces large semiprime components

This standalone helper uses eight explicit small-prime depth witnesses.
It proves the height needed by the exact local semiprime classification.
It does not assert that simultaneous semiprime factorizations exist.
-/

namespace Research.Erdos396.AlignedSemiprimeHeight

private theorem extend_height {L A b k : ℕ} (hL : 0 < L)
    (hA : L ^ k < A) (hb : L ≤ b) : L ^ (k + 1) < A * b := by
  rw [pow_succ]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hA hL)
    (Nat.mul_le_mul_left A hb)

private theorem height_of_depth {N L : ℕ} (hL : 19 ≤ L)
    (hdepth : ∀ r : ℕ, r.Prime → r ≤ L →
      ∃ a : ℕ, r ^ a ∣ N + 1 ∧ L < r ^ a) :
    L ^ 8 < N + 1 := by
  have hLpos : 0 < L := by omega
  obtain ⟨a2, hd2, hl2⟩ := hdepth 2 (by norm_num) (by omega)
  obtain ⟨a3, hd3, hl3⟩ := hdepth 3 (by norm_num) (by omega)
  obtain ⟨a5, hd5, hl5⟩ := hdepth 5 (by norm_num) (by omega)
  obtain ⟨a7, hd7, hl7⟩ := hdepth 7 (by norm_num) (by omega)
  obtain ⟨a11, hd11, hl11⟩ := hdepth 11 (by norm_num) (by omega)
  obtain ⟨a13, hd13, hl13⟩ := hdepth 13 (by norm_num) (by omega)
  obtain ⟨a17, hd17, hl17⟩ := hdepth 17 (by norm_num) (by omega)
  obtain ⟨a19, hd19, hl19⟩ := hdepth 19 (by norm_num) (by omega)
  have hc3 : (2 ^ a2).Coprime (3 ^ a3) := by
    exact Nat.Coprime.pow a2 a3 (by decide : Nat.Coprime 2 3)
  have hdprod3 : 2 ^ a2 * 3 ^ a3 ∣ N + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hc3 hd2 hd3
  have hc5 : (2 ^ a2 * 3 ^ a3).Coprime (5 ^ a5) := by
    apply Nat.Coprime.mul_left
    · exact Nat.Coprime.pow a2 a5 (by decide : Nat.Coprime 2 5)
    · exact Nat.Coprime.pow a3 a5 (by decide : Nat.Coprime 3 5)
  have hdprod5 : 2 ^ a2 * 3 ^ a3 * 5 ^ a5 ∣ N + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hc5 hdprod3 hd5
  have hc7 : (2 ^ a2 * 3 ^ a3 * 5 ^ a5).Coprime (7 ^ a7) := by
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.mul_left
      · exact Nat.Coprime.pow a2 a7 (by decide : Nat.Coprime 2 7)
      · exact Nat.Coprime.pow a3 a7 (by decide : Nat.Coprime 3 7)
    · exact Nat.Coprime.pow a5 a7 (by decide : Nat.Coprime 5 7)
  have hdprod7 : 2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7 ∣ N + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hc7 hdprod5 hd7
  have hc11 : (2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7).Coprime (11 ^ a11) := by
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.mul_left
      · apply Nat.Coprime.mul_left
        · exact Nat.Coprime.pow a2 a11 (by decide : Nat.Coprime 2 11)
        · exact Nat.Coprime.pow a3 a11 (by decide : Nat.Coprime 3 11)
      · exact Nat.Coprime.pow a5 a11 (by decide : Nat.Coprime 5 11)
    · exact Nat.Coprime.pow a7 a11 (by decide : Nat.Coprime 7 11)
  have hdprod11 : 2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7 * 11 ^ a11 ∣ N + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hc11 hdprod7 hd11
  have hc13 : (2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7 * 11 ^ a11).Coprime (13 ^ a13) := by
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.mul_left
      · apply Nat.Coprime.mul_left
        · apply Nat.Coprime.mul_left
          · exact Nat.Coprime.pow a2 a13 (by decide : Nat.Coprime 2 13)
          · exact Nat.Coprime.pow a3 a13 (by decide : Nat.Coprime 3 13)
        · exact Nat.Coprime.pow a5 a13 (by decide : Nat.Coprime 5 13)
      · exact Nat.Coprime.pow a7 a13 (by decide : Nat.Coprime 7 13)
    · exact Nat.Coprime.pow a11 a13 (by decide : Nat.Coprime 11 13)
  have hdprod13 : 2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7 * 11 ^ a11 * 13 ^ a13 ∣ N + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hc13 hdprod11 hd13
  have hc17 : (2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7 * 11 ^ a11 * 13 ^ a13).Coprime (17 ^ a17) := by
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.mul_left
      · apply Nat.Coprime.mul_left
        · apply Nat.Coprime.mul_left
          · apply Nat.Coprime.mul_left
            · exact Nat.Coprime.pow a2 a17 (by decide : Nat.Coprime 2 17)
            · exact Nat.Coprime.pow a3 a17 (by decide : Nat.Coprime 3 17)
          · exact Nat.Coprime.pow a5 a17 (by decide : Nat.Coprime 5 17)
        · exact Nat.Coprime.pow a7 a17 (by decide : Nat.Coprime 7 17)
      · exact Nat.Coprime.pow a11 a17 (by decide : Nat.Coprime 11 17)
    · exact Nat.Coprime.pow a13 a17 (by decide : Nat.Coprime 13 17)
  have hdprod17 : 2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7 * 11 ^ a11 * 13 ^ a13 * 17 ^ a17 ∣ N + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hc17 hdprod13 hd17
  have hc19 : (2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7 * 11 ^ a11 * 13 ^ a13 * 17 ^ a17).Coprime (19 ^ a19) := by
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.mul_left
      · apply Nat.Coprime.mul_left
        · apply Nat.Coprime.mul_left
          · apply Nat.Coprime.mul_left
            · apply Nat.Coprime.mul_left
              · exact Nat.Coprime.pow a2 a19 (by decide : Nat.Coprime 2 19)
              · exact Nat.Coprime.pow a3 a19 (by decide : Nat.Coprime 3 19)
            · exact Nat.Coprime.pow a5 a19 (by decide : Nat.Coprime 5 19)
          · exact Nat.Coprime.pow a7 a19 (by decide : Nat.Coprime 7 19)
        · exact Nat.Coprime.pow a11 a19 (by decide : Nat.Coprime 11 19)
      · exact Nat.Coprime.pow a13 a19 (by decide : Nat.Coprime 13 19)
    · exact Nat.Coprime.pow a17 a19 (by decide : Nat.Coprime 17 19)
  have hdprod19 : 2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7 * 11 ^ a11 * 13 ^ a13 * 17 ^ a17 * 19 ^ a19 ∣ N + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hc19 hdprod17 hd19
  have hs1 : L ^ 1 < 2 ^ a2 := by simpa only [pow_one] using hl2
  have hs2 : L ^ 2 < 2 ^ a2 * 3 ^ a3 :=
    extend_height hLpos hs1 (Nat.le_of_lt hl3)
  have hs3 : L ^ 3 < 2 ^ a2 * 3 ^ a3 * 5 ^ a5 :=
    extend_height hLpos hs2 (Nat.le_of_lt hl5)
  have hs4 : L ^ 4 < 2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7 :=
    extend_height hLpos hs3 (Nat.le_of_lt hl7)
  have hs5 : L ^ 5 < 2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7 * 11 ^ a11 :=
    extend_height hLpos hs4 (Nat.le_of_lt hl11)
  have hs6 : L ^ 6 < 2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7 * 11 ^ a11 * 13 ^ a13 :=
    extend_height hLpos hs5 (Nat.le_of_lt hl13)
  have hs7 : L ^ 7 < 2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7 * 11 ^ a11 * 13 ^ a13 * 17 ^ a17 :=
    extend_height hLpos hs6 (Nat.le_of_lt hl17)
  have hs8 : L ^ 8 < 2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7 * 11 ^ a11 * 13 ^ a13 * 17 ^ a17 * 19 ^ a19 :=
    extend_height hLpos hs7 (Nat.le_of_lt hl19)
  exact hs8.trans_le (Nat.le_of_dvd (Nat.succ_pos N) hdprod19)

private theorem size_of_height {L c p q : ℕ} (hL : 19 ≤ L) (hcL : c ≤ L)
    (hproduct : L ^ 7 ≤ p * q) (hratio : q < 2 * c * p) :
    4 * L ^ 2 < p := by
  have hLpos : 0 < L := by omega
  have hp_pos : 0 < p := by
    by_contra h
    have hpzero : p = 0 := by omega
    rw [hpzero, zero_mul] at hproduct
    have hpos : 0 < L ^ 7 := pow_pos hLpos _
    omega
  by_contra h
  have hpbound : p ≤ 4 * L ^ 2 := by omega
  have hsquare : p * p ≤ (4 * L ^ 2) * (4 * L ^ 2) :=
    Nat.mul_le_mul hpbound hpbound
  have hLsquare : 32 < L ^ 2 := by
    have hsq := Nat.mul_le_mul hL hL
    nlinarith only [hsq]
  have hpowpos : 0 < L ^ 5 := pow_pos hLpos _
  have hsmall : p * q < L ^ 7 := by
    calc
      p * q < p * (2 * c * p) := mul_lt_mul_of_pos_left hratio hp_pos
      _ = (2 * c) * (p * p) := by ring
      _ ≤ (2 * L) * ((4 * L ^ 2) * (4 * L ^ 2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hcL) hsquare
      _ = 32 * L ^ 5 := by ring
      _ < L ^ 2 * L ^ 5 := mul_lt_mul_of_pos_right hLsquare hpowpos
      _ = L ^ 7 := by ring
  omega

/-- Exact alignment depth supplies the height and the uniform component-prime
size threshold for any normalized semiprime in the necessary ratio range.
The arithmetic implication does not need primality of the two components. -/
theorem depth_forces_size {N L c p q : ℕ} (hL : 19 ≤ L)
    (hdepth : ∀ r : ℕ, r.Prime → r ≤ L →
      ∃ a : ℕ, r ^ a ∣ N + 1 ∧ L < r ^ a)
    (hc : 1 ≤ c) (hcL : c ≤ L)
    (hnormal : N + 1 = c * (p * q + 1)) (hratio : q < 2 * c * p) :
    L ^ 8 < N + 1 ∧ L ^ 7 ≤ p * q ∧ 4 * L ^ 2 < p := by
  have hheight := height_of_depth hL hdepth
  have hproduct : L ^ 7 ≤ p * q := by
    by_contra h
    have hsmall : p * q + 1 ≤ L ^ 7 := by omega
    have hbound := Nat.mul_le_mul hcL hsmall
    rw [← hnormal, show L * L ^ 7 = L ^ 8 by ring] at hbound
    omega
  exact ⟨hheight, hproduct, size_of_height hL hcL hproduct hratio⟩

end Research.Erdos396.AlignedSemiprimeHeight


/-!
Exact deep R4 alignment supplies prime-power depth for every prime p ≤ L.

The three private factorial helpers below are adapted from the existing
same-repository reduction
reductions/Erdos396.erdos_396.R1.H2.R1.H3.R4.lean,
Git blob dc5d6dd8b3463f8d5600dea352d6ee35bd440c63 at snapshot
3b6b263ff8e2e361638a5e5ba920cb7989d174dc.
They retain the existing R4 proof; its odd-prime alignment follows R2 and
@futurum-dev's checked small-prime argument.
This file packages the depth interface; it is not a new catalog solution.
-/

open Finset
open scoped BigOperators

namespace Research.Erdos396.MersenneAlignmentDepth

private lemma two_rows_dvd_factorial {x y L : ℕ} (hx : 1 ≤ x) (hxL : x ≤ L)
    (hy : 1 ≤ y) (hyL : y ≤ L) (hxy : x ≠ y) : x * y ∣ L.factorial := by
  have hprod : x * y = ∏ z ∈ ({x - 1, y - 1} : Finset ℕ), (z + 1) := by
    rw [prod_pair (by omega)]
    congr 1 <;> omega
  rw [← prod_range_add_one_eq_factorial, hprod]
  apply prod_dvd_prod_of_subset
  intro z hz
  simp only [mem_insert, mem_singleton] at hz
  exact mem_range.mpr (by omega)

private theorem factorial_split {L s : ℕ}
    (hv : s - 1 ≤ L.factorial.factorization 2) :
    2 ^ (s - 1) * (L.factorial / 2 ^ (s - 1)) = L.factorial :=
  Nat.mul_div_cancel'
    ((Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero L)).mpr hv)

private lemma small_pow_odd {p L s : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (hv : s - 1 ≤ L.factorial.factorization 2) (hpL : p ≤ L) :
    p ^ (max (L.factorial.factorization p) (Nat.log p L + 1)) ∣
      (L.factorial / 2 ^ (s - 1) *
        ∏ p ∈ (Ioc (L / 2) L).filter Nat.Prime, p) := by
  let m := Nat.log p L
  let P := ∏ q ∈ (Ioc (L / 2) L).filter Nat.Prime, q
  have hf := factorial_split hv
  have hLn : L ≠ 0 := (hp.pos.trans_le hpL).ne'
  have hm : 1 ≤ m :=
    (Nat.le_log_iff_pow_le hp.one_lt hLn).mpr (by simpa using hpL)
  have hpm := Nat.pow_log_le_self p hLn
  have hF : p ^ L.factorial.factorization p ∣ L.factorial * P :=
    ((hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero L)).mpr le_rfl).mul_right P
  have hF' : p ^ (m + 1) ∣ L.factorial * P := by
    by_cases htwo : 2 * p ≤ L
    · apply Dvd.dvd.mul_right
      by_cases hme : m = 1
      · have hprod := two_rows_dvd_factorial (x := p) (y := 2 * p) hp.pos hpL
          (by have := hp.pos; omega) htwo (by have := hp.pos; omega)
        have haux : p ^ 2 ∣ p * (2 * p) := ⟨2, by ring⟩
        rw [hme]
        exact haux.trans hprod
      · have hne : p ^ m ≠ p := by
          have hpp : p < p ^ 2 := by nlinarith [hp.two_le]
          exact ne_of_gt (hpp.trans_le (Nat.pow_le_pow_right hp.pos (by omega)))
        rw [pow_succ]
        exact two_rows_dvd_factorial (pow_pos hp.pos _) hpm hp.pos hpL hne
    · have hlt : L < p ^ 2 := by nlinarith [hp.two_le]
      have he : m = 1 := by
        have ht := Nat.log_lt_of_lt_pow (by omega : L ≠ 0) hlt
        change m < 2 at ht
        omega
      have hprod : p ∣ P := dvd_prod_of_mem _ (mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨by omega, hpL⟩, hp⟩)
      simpa [he, pow_two] using mul_dvd_mul (Nat.dvd_factorial hp.pos hpL) hprod
  have hfull : p ^ max (L.factorial.factorization p) (m + 1) ∣
      2 ^ (s - 1) * (L.factorial / 2 ^ (s - 1) *
        ∏ p ∈ (Ioc (L / 2) L).filter Nat.Prime, p) := by
    rw [← mul_assoc, hf]
    rcases max_choice (L.factorial.factorization p) (m + 1) with e | e
    · simpa only [e] using hF
    · simpa only [e] using hF'
  have hcp : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr (fun h => hp₂
    (le_antisymm (Nat.le_of_dvd (by decide) h) hp.two_le))
  exact ((hcp.pow_right _).pow_left _).dvd_of_dvd_mul_left hfull

/-- The reduced factorial alignment gives a power exceeding L at every small prime.
The additional Mersenne-divisor hypothesis used for full R4 payment is not needed
for this depth consequence. -/
theorem prime_power_depth (N L s : ℕ)
    (hbudget : s - 1 ≤ L.factorial.factorization 2)
    (hbinary : L < 2 ^ (L.factorial.factorization 2 - (s - 1)))
    (halign : (L.factorial / 2 ^ (s - 1) *
      ∏ p ∈ (Ioc (L / 2) L).filter Nat.Prime, p) ∣ N + 1) :
    ∀ p : ℕ, p.Prime → p ≤ L →
      ∃ a : ℕ, p ^ a ∣ N + 1 ∧ L < p ^ a := by
  intro p hp hpL
  by_cases hp₂ : p = 2
  · subst p
    have hf := factorial_split hbudget
    have hquot : L.factorial / 2 ^ (s - 1) ≠ 0 := by
      intro hz
      exact Nat.factorial_ne_zero L (by simpa [hz] using hf.symm)
    have hval : s - 1 + (L.factorial / 2 ^ (s - 1)).factorization 2 =
        L.factorial.factorization 2 := by
      have h := congrArg (fun x : ℕ => x.factorization 2) hf
      rwa [Nat.factorization_mul (pow_ne_zero _ (by decide)) hquot,
        Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two] at h
    have hpow : 2 ^ (L.factorial.factorization 2 - (s - 1)) ∣
        L.factorial / 2 ^ (s - 1) :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hquot).mpr (by omega)
    exact ⟨_, (hpow.mul_right _).trans halign, hbinary⟩
  · let a := max (L.factorial.factorization p) (Nat.log p L + 1)
    have hpow : p ^ a ∣ (L.factorial / 2 ^ (s - 1) *
        ∏ p ∈ (Ioc (L / 2) L).filter Nat.Prime, p) :=
      small_pow_odd hp hp₂ hbudget hpL
    have hlarge : L < p ^ a :=
      (Nat.lt_pow_succ_log_self hp.one_lt L).trans_le
        (Nat.pow_le_pow_right hp.pos (le_max_right _ _))
    exact ⟨a, hpow.trans halign, hlarge⟩

end Research.Erdos396.MersenneAlignmentDepth


/-!
# Exact semiprime criterion for an aligned descending window

This composition characterizes full-window payment inside the simultaneous
semiprime branch. It assumes the component factorizations and the complete
small-prime payment. It does not construct any common endpoint.

The first two private helpers below retain the exact proof bodies from the
kernel-checked BalancedSemiprimeWindow.v1.append.lean. The new composition uses
the separately reviewed ratio boundary, exact local valuations, and eight-prime
height theorem. Its final wrapper obtains depth from the actual reduced-factorial
alignment. One final theorem is selected for checking; copied dependencies are
not counted as additional new results.
-/

namespace Research.Erdos396.AlignedSemiprimeCriterion

open scoped BigOperators

private theorem residue_of_window_divisor {r N L j : ℕ}
    (hN : L ≤ N) (hLr : L ≤ r) (hj : j < L) (hd : r ∣ N - j) :
    N % r = j := by
  have hjN : j ≤ N := by omega
  have hjr : j < r := by omega
  calc
    N % r = ((N - j) + j) % r := by rw [Nat.sub_add_cancel hjN]
    _ = j := by simp only [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add,
      Nat.mod_eq_of_lt hjr]

private theorem large_prime_payment_of_local {r N L : ℕ}
    (hN : L ≤ N) (hLr : L ≤ r)
    (hlocal : ∀ j : ℕ, j < L →
      (N - j).factorization r ≤ N.centralBinom.factorization r) :
    (N.descFactorial L).factorization r ≤ N.centralBinom.factorization r := by
  classical
  have hnonzero : ∀ j ∈ Finset.range L, N - j ≠ 0 := by
    intro j hj
    have := Finset.mem_range.mp hj
    omega
  rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply hnonzero]
  by_cases hex : ∃ j ∈ Finset.range L, r ∣ N - j
  · obtain ⟨j, hj, hd⟩ := hex
    have hrest : ∀ i ∈ Finset.range L, i ≠ j → (N - i).factorization r = 0 := by
      intro i hi hij
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdi
      have hNj := residue_of_window_divisor hN hLr (Finset.mem_range.mp hj) hd
      have hNi := residue_of_window_divisor hN hLr (Finset.mem_range.mp hi) hdi
      exact hij (hNi.symm.trans hNj)
    rw [Finset.sum_eq_single j hrest (by intro hnot; exact (hnot hj).elim)]
    exact hlocal j (Finset.mem_range.mp hj)
  · have hz : ∑ j ∈ Finset.range L, (N - j).factorization r = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      exact hex ⟨j, hj, hd⟩
    rw [hz]
    exact Nat.zero_le _

private theorem normalized_equations {N L c p q : ℕ}
    (hN : L ≤ N) (hc1 : 1 ≤ c) (hcL : c ≤ L)
    (hterm : N + 1 - c = c * p * q) :
    N = c * p * q + (c - 1) ∧ N + 1 = c * (p * q + 1) := by
  have hNeq : N = c * p * q + (c - 1) := by omega
  refine ⟨hNeq, ?_⟩
  calc
    N + 1 = c * p * q + (c - 1) + 1 := by rw [hNeq]
    _ = c * p * q + c := by rw [Nat.add_assoc, Nat.sub_add_cancel hc1]
    _ = c * (p * q + 1) := by ring

private theorem term_pair_payment_iff {N L c p q : ℕ}
    (hL : 19 ≤ L) (hN : L ≤ N)
    (hdepth : ∀ r : ℕ, r.Prime → r ≤ L →
      ∃ a : ℕ, r ^ a ∣ N + 1 ∧ L < r ^ a)
    (hc1 : 1 ≤ c) (hcL : c ≤ L) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hterm : N + 1 - c = c * p * q)
    (hratio : q < 2 * c * p) :
    ((1 ≤ N.centralBinom.factorization p ∧
      1 ≤ N.centralBinom.factorization q) ↔
      (p ≤ 2 * ((c * q) % p) ∧ q ≤ 2 * ((c * p) % q))) := by
  obtain ⟨hNeq, hnormal⟩ := normalized_equations hN hc1 hcL hterm
  have hheight := Research.Erdos396.AlignedSemiprimeHeight.depth_forces_size
    hL hdepth hc1 hcL hnormal hratio
  have hcsquare : c ^ 2 ≤ L ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul hcL hcL
  have hlarge : 4 * c ^ 2 < p :=
    (Nat.mul_le_mul_left 4 hcsquare).trans_lt hheight.2.2
  have hclass := Research.Erdos396.SemiprimeExactValuation.pair_classification
    hc1 hp hq hlarge hpq hratio
  rw [← hNeq] at hclass
  exact hclass.2.2

private theorem pair_payment_of_window {N L c p q : ℕ}
    (hN : L ≤ N) (hc1 : 1 ≤ c) (hcL : c ≤ L)
    (hp : p.Prime) (hq : q.Prime)
    (hterm : N + 1 - c = c * p * q)
    (hwhole : N.descFactorial L ∣ N.centralBinom) :
    1 ≤ N.centralBinom.factorization p ∧
      1 ≤ N.centralBinom.factorization q := by
  have hj : c - 1 < L := by omega
  have hshift : N + 1 - c = N - (c - 1) := by omega
  have htermwindow : N + 1 - c ∣ N.descFactorial L := by
    rw [hshift, Nat.descFactorial_eq_prod_range]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hj)
  have hpterm : p ∣ N + 1 - c := by
    rw [hterm]
    exact ⟨c * q, by ring⟩
  have hqterm : q ∣ N + 1 - c := by
    rw [hterm]
    exact ⟨c * p, by ring⟩
  have hppow : p ^ 1 ∣ N.centralBinom := by
    simpa only [pow_one] using (hpterm.trans htermwindow).trans hwhole
  have hqpow : q ^ 1 ∣ N.centralBinom := by
    simpa only [pow_one] using (hqterm.trans htermwindow).trans hwhole
  exact ⟨(hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero N)).mp hppow,
    (hq.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero N)).mp hqpow⟩

private theorem semiprime_term_payment {N L c p q r : ℕ}
    (hc1 : 1 ≤ c) (hcL : c ≤ L)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hterm : N + 1 - c = c * p * q)
    (hpay : 1 ≤ N.centralBinom.factorization p ∧
      1 ≤ N.centralBinom.factorization q) (hLr : L < r) :
    (N + 1 - c).factorization r ≤ N.centralBinom.factorization r := by
  have hcnz : c ≠ 0 := by omega
  have hfact : (N + 1 - c).factorization r =
      p.factorization r + q.factorization r := by
    rw [hterm,
      Nat.factorization_mul (mul_ne_zero hcnz hp.ne_zero) hq.ne_zero,
      Finsupp.add_apply, Nat.factorization_mul hcnz hp.ne_zero,
      Finsupp.add_apply, Nat.factorization_eq_zero_of_lt (hcL.trans_lt hLr),
      Nat.zero_add]
  rw [hfact]
  by_cases hpr : p = r
  · subst r
    simpa [hp.factorization, hq.factorization, ne_of_gt hpq, ne_of_lt hpq]
      using hpay.1
  · by_cases hqr : q = r
    · subst r
      simpa [hp.factorization, hq.factorization, ne_of_gt hpq, ne_of_lt hpq]
        using hpay.2
    · simp [hp.factorization, hq.factorization, hpr, hqr, Ne.symm hpr, Ne.symm hqr]

/-- In the simultaneous semiprime branch, depth removes the size restriction
from the exact two-residue local classification. -/
theorem window_dvd_iff_of_depth {N L : ℕ} {p q : ℕ → ℕ}
    (hL : 19 ≤ L) (hN : L ≤ N)
    (hdepth : ∀ r : ℕ, r.Prime → r ≤ L →
      ∃ a : ℕ, r ^ a ∣ N + 1 ∧ L < r ^ a)
    (hsmall : ∀ r : ℕ, r.Prime → r ≤ L →
      (N.descFactorial L).factorization r ≤ N.centralBinom.factorization r)
    (hterms : ∀ c : ℕ, 1 ≤ c → c ≤ L →
      (p c).Prime ∧ (q c).Prime ∧ L < p c ∧ p c < q c ∧
        N + 1 - c = c * p c * q c) :
    (N.descFactorial L ∣ N.centralBinom ↔
      ∀ c : ℕ, 1 ≤ c → c ≤ L →
        q c < 2 * c * p c ∧
        p c ≤ 2 * ((c * q c) % p c) ∧
        q c ≤ 2 * ((c * p c) % q c)) := by
  constructor
  · intro hwhole c hc1 hcL
    obtain ⟨hp, hq, hLp, hpq, hterm⟩ := hterms c hc1 hcL
    have hpay := pair_payment_of_window hN hc1 hcL hp hq hterm hwhole
    have hratio : q c < 2 * c * p c := by
      by_contra h
      have hboundary : 2 * c * p c ≤ q c := by omega
      have hz := Research.Erdos396.SemiprimeRatioBoundary.larger_prime_zero_of_ratio
        hc1 hp hq (hcL.trans_lt hLp) hpq hboundary
      have hNeq := (normalized_equations hN hc1 hcL hterm).1
      rw [← hNeq] at hz
      have hpositive := hpay.2
      omega
    exact ⟨hratio, (term_pair_payment_iff hL hN hdepth hc1 hcL
      hp hq hpq hterm hratio).mp hpay⟩
  · intro hconditions
    have hnonzero : N.descFactorial L ≠ 0 := by
      rw [Nat.descFactorial_eq_prod_range]
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      have := Finset.mem_range.mp hj
      omega
    apply (Nat.factorization_le_iff_dvd hnonzero (Nat.centralBinom_ne_zero N)).mp
    apply Finsupp.le_def.mpr
    intro r
    by_cases hr : r.Prime
    · by_cases hrL : r ≤ L
      · exact hsmall r hr hrL
      · have hLr : L < r := by omega
        apply large_prime_payment_of_local hN (Nat.le_of_lt hLr)
        intro j hj
        have hc1 : 1 ≤ j + 1 := by omega
        have hcL : j + 1 ≤ L := by omega
        obtain ⟨hp, hq, hLp, hpq, hterm⟩ := hterms (j + 1) hc1 hcL
        obtain ⟨hratio, hpres, hqres⟩ := hconditions (j + 1) hc1 hcL
        have hpay := (term_pair_payment_iff hL hN hdepth hc1 hcL
          hp hq hpq hterm hratio).mpr ⟨hpres, hqres⟩
        have hlocal := semiprime_term_payment hc1 hcL hp hq hpq hterm hpay hLr
        have hshift : N + 1 - (j + 1) = N - j := by omega
        simpa only [hshift] using hlocal
    · rw [Nat.factorization_eq_zero_of_not_prime _ hr]
      exact Nat.zero_le _

/-- Exact characterization of full-window divisibility in the semiprime branch
under the reduced-factorial alignment. Small-prime payment is explicit: depth
alone is not used as a substitute for the complete registered R4 payment. -/
theorem window_dvd_iff (N L s : ℕ) (p q : ℕ → ℕ)
    (hL : 19 ≤ L) (hN : L ≤ N)
    (hbudget : s - 1 ≤ L.factorial.factorization 2)
    (hbinary : L < 2 ^ (L.factorial.factorization 2 - (s - 1)))
    (halign : (L.factorial / 2 ^ (s - 1) *
      ∏ r ∈ (Finset.Ioc (L / 2) L).filter Nat.Prime, r) ∣ N + 1)
    (hsmall : ∀ r : ℕ, r.Prime → r ≤ L →
      (N.descFactorial L).factorization r ≤ N.centralBinom.factorization r)
    (hterms : ∀ c : ℕ, 1 ≤ c → c ≤ L →
      (p c).Prime ∧ (q c).Prime ∧ L < p c ∧ p c < q c ∧
        N + 1 - c = c * p c * q c) :
    (N.descFactorial L ∣ N.centralBinom ↔
      ∀ c : ℕ, 1 ≤ c → c ≤ L →
        q c < 2 * c * p c ∧
        p c ≤ 2 * ((c * q c) % p c) ∧
        q c ≤ 2 * ((c * p c) % q c)) := by
  exact window_dvd_iff_of_depth hL hN
    (Research.Erdos396.MersenneAlignmentDepth.prime_power_depth
      N L s hbudget hbinary halign) hsmall hterms

end Research.Erdos396.AlignedSemiprimeCriterion


namespace Research.Erdos396.AlignedSemiprimeCriterion.Guards

theorem window_dvd_iff : ∀ (N L s : ℕ) (p q : ℕ → ℕ),
    19 ≤ L → L ≤ N →
    s - 1 ≤ L.factorial.factorization 2 →
    L < 2 ^ (L.factorial.factorization 2 - (s - 1)) →
    (L.factorial / 2 ^ (s - 1) *
      ∏ r ∈ (Finset.Ioc (L / 2) L).filter Nat.Prime, r) ∣ N + 1 →
    (∀ r : ℕ, r.Prime → r ≤ L →
      (N.descFactorial L).factorization r ≤ N.centralBinom.factorization r) →
    (∀ c : ℕ, 1 ≤ c → c ≤ L →
      (p c).Prime ∧ (q c).Prime ∧ L < p c ∧ p c < q c ∧
        N + 1 - c = c * p c * q c) →
    (N.descFactorial L ∣ N.centralBinom ↔
      ∀ c : ℕ, 1 ≤ c → c ≤ L →
        q c < 2 * c * p c ∧
        p c ≤ 2 * ((c * q c) % p c) ∧
        q c ≤ 2 * ((c * p c) % q c)) :=
  _root_.Research.Erdos396.AlignedSemiprimeCriterion.window_dvd_iff

end Research.Erdos396.AlignedSemiprimeCriterion.Guards


#print axioms _root_.Research.Erdos396.AlignedSemiprimeCriterion.window_dvd_iff
#print axioms _root_.Research.Erdos396.AlignedSemiprimeCriterion.Guards.window_dvd_iff
