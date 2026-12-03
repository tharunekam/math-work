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
# A paid aligned window has no normalized pure prime power

This formalizes the previously reviewed ordinary obstruction. It uses the exact
block valuation and the eight-prime alignment depth bound. It does not invoke
an all-prime squared-size obstruction: that stronger-looking shortcut is not
valid for the intermediate primes just above the window width.

The low-digit valuation proof is retained from SemiprimeExactValuation.v1.
Only the final no-prime-power theorem is selected for verification.
-/

namespace Research.Erdos396.AlignedPrimePowerExclusion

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

private theorem low_digit_bound {p b : ℕ} (hp : p.Prime) (hb : b < p) :
    b.centralBinom.factorization p ≤ 1 := by
  rw [low_digit_valuation hp hb]
  have hquot : (2 * b) / p < 2 :=
    (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
  omega

private theorem boundary_correction_zero {c p e : ℕ}
    (hp : p.Prime) (hcp : c < p) (he : 1 ≤ e) :
    (2 * (c - 1) / p ^ e) * (2 * c + 1).factorization p = 0 := by
  have hp_le : p ≤ p ^ e := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp.pos he
  by_cases hd : p ∣ 2 * c + 1
  · have hquot : (2 * c + 1) / p < 2 :=
      (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
    have hmul : (2 * c + 1) / p * p = 2 * c + 1 := Nat.div_mul_cancel hd
    have hquotpos : 0 < (2 * c + 1) / p := by
      have hdivbound : 1 ≤ (2 * c + 1) / p :=
        (Nat.le_div_iff_mul_le hp.pos).mpr (by
          simpa only [one_mul] using
            (Nat.le_of_dvd (by omega : 0 < 2 * c + 1) hd))
      exact hdivbound
    have hquotone : (2 * c + 1) / p = 1 := by omega
    have hpeq : p = 2 * c + 1 := by
      simpa only [hquotone, one_mul] using hmul
    have hlow : 2 * (c - 1) < p ^ e := by omega
    rw [Nat.div_eq_of_lt hlow, zero_mul]
  · rw [Nat.factorization_eq_zero_of_not_dvd hd, mul_zero]

/-- Under the actual prime-power depth consequence of alignment, no normalized
window factor can be a pure power of a prime above the window width if the full
window divides the central binomial coefficient. The exponent may be zero in
the statement; that case is excluded by depth alone. -/
theorem no_normalized_prime_power {N L c p e : ℕ}
    (hL : 19 ≤ L) (hN : L ≤ N)
    (hdepth : ∀ r : ℕ, r.Prime → r ≤ L →
      ∃ a : ℕ, r ^ a ∣ N + 1 ∧ L < r ^ a)
    (hc1 : 1 ≤ c) (hcL : c ≤ L) (hp : p.Prime) (hLp : L < p)
    (hterm : N + 1 - c = c * p ^ e) :
    ¬ N.descFactorial L ∣ N.centralBinom := by
  intro hwhole
  have hcp : c < p := hcL.trans_lt hLp
  have hNeq : N = c * p ^ e + (c - 1) := by omega
  have hnormal : N + 1 = c * (p ^ e * 1 + 1) := by
    simp only [mul_one]
    calc
      N + 1 = c * p ^ e + (c - 1) + 1 := by rw [hNeq]
      _ = c * p ^ e + c := by rw [Nat.add_assoc, Nat.sub_add_cancel hc1]
      _ = c * (p ^ e + 1) := by ring
  have hpowpos : 1 ≤ p ^ e := pow_pos hp.pos _
  have hproductpos : 1 ≤ c * p ^ e := by
    simpa only [one_mul] using Nat.mul_le_mul hc1 hpowpos
  have hratio : 1 < 2 * c * p ^ e := by
    nlinarith only [hproductpos]
  have hheight := Research.Erdos396.AlignedSemiprimeHeight.depth_forces_size
    hL hdepth hc1 hcL hnormal hratio
  have hsize : 4 * L ^ 2 < p ^ e := hheight.2.2
  by_cases hezero : e = 0
  · rw [hezero, pow_zero] at hsize
    have hLsquarepos : 0 < L ^ 2 := pow_pos (by omega) _
    omega
  · have hepos : 1 ≤ e := by omega
    have hp_le : p ≤ p ^ e := by
      simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hepos
    have hj : c - 1 < p ^ e := by omega
    have hcorrection := boundary_correction_zero hp hcp hepos
    have hblock := centralBinom_block_valuation (p := p) (e := e)
      (q := c) (j := c - 1) hp hj
    have hendpoint : p ^ e * c + (c - 1) = N := by
      rw [hNeq]
      ring
    rw [hendpoint, hcorrection, Nat.add_zero] at hblock
    have hlow : (c - 1).centralBinom.factorization p ≤ 1 :=
      low_digit_bound hp (by omega)
    have hhigh : c.centralBinom.factorization p ≤ 1 := low_digit_bound hp hcp
    have hpayment_bound : N.centralBinom.factorization p ≤ 2 := by omega
    have hindex : c - 1 < L := by omega
    have hshift : N + 1 - c = N - (c - 1) := by omega
    have htermwindow : N + 1 - c ∣ N.descFactorial L := by
      rw [hshift, Nat.descFactorial_eq_prod_range]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hindex)
    have hpowterm : p ^ e ∣ N + 1 - c := by
      rw [hterm]
      exact Nat.dvd_mul_left (p ^ e) c
    have hepaid : e ≤ N.centralBinom.factorization p :=
      (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero N)).mp
        ((hpowterm.trans htermwindow).trans hwhole)
    have he_le_two : e ≤ 2 := hepaid.trans hpayment_bound
    have hp_le_two_c : p ≤ 2 * c := by
      by_contra h
      have hdouble : 2 * c < p := by omega
      have hczero : c.centralBinom.factorization p = 0 := by
        rw [low_digit_valuation hp hcp, Nat.div_eq_of_lt hdouble]
      have hjzero : (c - 1).centralBinom.factorization p = 0 := by
        rw [low_digit_valuation hp (by omega),
          Nat.div_eq_of_lt (by omega : 2 * (c - 1) < p)]
      rw [hczero, hjzero] at hblock
      omega
    have hpbound : p ≤ 2 * L := hp_le_two_c.trans (Nat.mul_le_mul_left 2 hcL)
    have hsquare : p ^ 2 ≤ 4 * L ^ 2 := by
      have hsq := Nat.mul_le_mul hpbound hpbound
      nlinarith only [hsq]
    have hsmall : p ^ e ≤ 4 * L ^ 2 :=
      (Nat.pow_le_pow_right hp.pos he_le_two).trans hsquare
    omega

end Research.Erdos396.AlignedPrimePowerExclusion


namespace Research.Erdos396.AlignedPrimePowerExclusion.Guards

theorem no_normalized_prime_power : ∀ {N L c p e : ℕ},
    19 ≤ L → L ≤ N →
    (∀ r : ℕ, r.Prime → r ≤ L →
      ∃ a : ℕ, r ^ a ∣ N + 1 ∧ L < r ^ a) →
    1 ≤ c → c ≤ L → p.Prime → L < p →
    N + 1 - c = c * p ^ e →
    ¬ N.descFactorial L ∣ N.centralBinom :=
  _root_.Research.Erdos396.AlignedPrimePowerExclusion.no_normalized_prime_power

end Research.Erdos396.AlignedPrimePowerExclusion.Guards


#print axioms _root_.Research.Erdos396.AlignedPrimePowerExclusion.no_normalized_prime_power
#print axioms _root_.Research.Erdos396.AlignedPrimePowerExclusion.Guards.no_normalized_prime_power
