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
End-to-end obstruction under the exact reduced-factorial alignment.

The dependency bodies below derive from independently reviewed frozen files.
Their leading Mathlib imports are consolidated; two proof blocks have explicit
compiler repairs recorded in the accompanying provenance.
The final theorem composes them for the actual factorial modulus and binary
depth conditions. Reused dependency declarations are not separate new results.
No existence claim or full-window divisibility claim is made here.
-/

-- Preserved dependency: crt-analysis/continuation-0407/MersenneAlignmentDepth.lean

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


-- Dependency with recorded v2 compiler repair: target-analysis/AlignedWindowDepth.lean

/-!
Prime-power depth supplies the explicit normalized-alignment interface.

For each small prime p, it suffices that some power p^a dividing N + 1
exceeds the entire window width L. The exponent may depend on p. This is the
depth condition available from the deep Mersenne alignment, and does not
replace it with the different uniform-exponent condition p^L ∣ N + 1.
-/

namespace Research.Erdos396.AlignedWindowDepth

/-- Sufficient prime-power depth gives the exact quotient factorization and
all the prime-times-index divisibilities used by the aligned-window obstruction. -/
theorem normalized_alignment (N L : ℕ) (hL : 3 ≤ L)
    (hdepth : ∀ p : ℕ, p.Prime → p ≤ L →
      ∃ a : ℕ, p ^ a ∣ N + 1 ∧ L < p ^ a) :
    (∀ c : ℕ, 1 ≤ c → c ≤ L →
      N + 1 = c * ((N + 1) / c - 1 + 1)) ∧
    (∀ c : ℕ, 1 ≤ c → c ≤ L →
      ∀ p : ℕ, p.Prime → p ≤ L → p * c ∣ N + 1) := by
  have halign (c : ℕ) (hc1 : 1 ≤ c) (hcL : c ≤ L)
      (p : ℕ) (hp : p.Prime) (hpL : p ≤ L) : p * c ∣ N + 1 := by
    apply (Nat.factorization_prime_le_iff_dvd
      (mul_ne_zero hp.ne_zero (by omega : c ≠ 0)) (by omega : N + 1 ≠ 0)).mp
    intro q hq
    rw [Nat.factorization_mul hp.ne_zero (by omega : c ≠ 0), Finsupp.add_apply]
    by_cases hqL : q ≤ L
    · obtain ⟨a, hqa, hLa⟩ := hdepth q hq hqL
      have hcval : c.factorization q < a := by
        by_contra hnot
        have hdiv : q ^ a ∣ c :=
          (hq.pow_dvd_iff_le_factorization (by omega : c ≠ 0)).mpr (by omega)
        have hle : q ^ a ≤ c := Nat.le_of_dvd (by omega) hdiv
        omega
      have hpval : p.factorization q ≤ 1 := by
        rw [hp.factorization]
        simp only [Finsupp.single_apply]
        split_ifs <;> omega
      have hNval : a ≤ (N + 1).factorization q :=
        (hq.pow_dvd_iff_le_factorization (by omega : N + 1 ≠ 0)).mp hqa
      omega
    · have hqnp : ¬ q ∣ p := by
        intro hdiv
        have hle : q ≤ p := Nat.le_of_dvd hp.pos hdiv
        omega
      have hqnc : ¬ q ∣ c := by
        intro hdiv
        have hle : q ≤ c := Nat.le_of_dvd (by omega) hdiv
        omega
      rw [Nat.factorization_eq_zero_of_not_dvd hqnp,
        Nat.factorization_eq_zero_of_not_dvd hqnc]
      exact Nat.zero_le _
  refine ⟨?_, halign⟩
  intro c hc1 hcL
  have hcdiv : c ∣ N + 1 :=
    (Nat.dvd_mul_left c 2).trans (halign c hc1 hcL 2 Nat.prime_two (by omega))
  have hmul : c * ((N + 1) / c) = N + 1 := Nat.mul_div_cancel' hcdiv
  have hquot : 1 ≤ (N + 1) / c := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < c)).mpr
    simpa only [one_mul] using (Nat.le_of_dvd (by omega : 0 < N + 1) hcdiv)
  have hpred : (N + 1) / c - 1 + 1 = (N + 1) / c := by omega
  rw [hpred]
  exact hmul.symm

end Research.Erdos396.AlignedWindowDepth

-- Dependency with recorded v2 compiler repair: target-analysis/AlignedWindowObstruction.lean

/-!
Structural consequences of exact small-prime alignment for a descending window.

The interface uses explicit equations and divisibility hypotheses: for every
1 ≤ c ≤ L, N + 1 = c * (r c + 1), and p * c divides N + 1 for every prime
p ≤ L. These are the common arithmetic consequences of the deep Mersenne R4
alignment. The theorem does not assume any central-binomial divisibility.
-/

namespace Research.Erdos396.AlignedWindow

/-- The normalized factors are rough and pairwise coprime, and every original
window term is nonsquare. The modulus-three conclusion is retained explicitly. -/
theorem obstruction (N L : ℕ) (r : ℕ → ℕ) (hL : 3 ≤ L)
    (hfactor : ∀ c : ℕ, 1 ≤ c → c ≤ L → N + 1 = c * (r c + 1))
    (halign : ∀ c : ℕ, 1 ≤ c → c ≤ L →
      ∀ p : ℕ, p.Prime → p ≤ L → p * c ∣ N + 1) :
    (∀ c : ℕ, 1 ≤ c → c ≤ L →
      (∀ p : ℕ, p.Prime → p ≤ L → ¬ p ∣ r c) ∧
      r c % 3 = 2 ∧ c.Coprime (r c) ∧ ¬ IsSquare (N + 1 - c)) ∧
    (Set.Icc 1 L).Pairwise (fun c d => (r c).Coprime (r d)) := by
  have hplus (c : ℕ) (hc1 : 1 ≤ c) (hcL : c ≤ L)
      (p : ℕ) (hp : p.Prime) (hpL : p ≤ L) : p ∣ r c + 1 := by
    have hmul : c * p ∣ c * (r c + 1) := by
      rw [Nat.mul_comm c p, ← hfactor c hc1 hcL]
      exact halign c hc1 hcL p hp hpL
    exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < c) hmul
  have hsmall (c : ℕ) (hc1 : 1 ≤ c) (hcL : c ≤ L)
      (p : ℕ) (hp : p.Prime) (hpL : p ≤ L) : ¬ p ∣ r c := by
    intro hpr
    have hone : p ∣ 1 :=
      (Nat.dvd_add_iff_right hpr).mpr (hplus c hc1 hcL p hp hpL)
    have hle : p ≤ 1 := Nat.le_of_dvd (by decide) hone
    have hge := hp.two_le
    omega
  have hmod (c : ℕ) (hc1 : 1 ≤ c) (hcL : c ≤ L) : r c % 3 = 2 := by
    have hz := Nat.mod_eq_zero_of_dvd (hplus c hc1 hcL 3 (by norm_num) hL)
    omega
  have hcoprime (c : ℕ) (hc1 : 1 ≤ c) (hcL : c ≤ L) : c.Coprime (r c) := by
    by_contra hnot
    obtain ⟨p, hp, hpc, hpr⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    exact hsmall c hc1 hcL p hp
      ((Nat.le_of_dvd (by omega : 0 < c) hpc).trans hcL) hpr
  have hnonsquare (c : ℕ) (hc1 : 1 ≤ c) (hcL : c ≤ L) :
      ¬ IsSquare (N + 1 - c) := by
    intro hsq
    have hterm : N + 1 - c = c * r c := by
      rw [hfactor c hc1 hcL, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
    have hprod : IsSquare (c * r c) := by simpa only [hterm] using hsq
    have hrsq : IsSquare (r c) := by
      obtain ⟨a, ha⟩ := hprod
      have hg : Nat.gcd (r c) c = 1 := (hcoprime c hc1 hcL).symm
      have hunit : IsUnit (gcd (r c) c) := by
        change IsUnit (Nat.gcd (r c) c)
        rw [hg]
        exact isUnit_one
      have hpow : r c * c = a ^ 2 := by
        calc
          r c * c = c * r c := Nat.mul_comm _ _
          _ = a * a := ha
          _ = a ^ 2 := (pow_two a).symm
      obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow hunit hpow
      exact ⟨b, by simpa only [pow_two] using hb⟩
    obtain ⟨a, ha⟩ := hrsq
    have hrem := hmod c hc1 hcL
    rw [ha, Nat.mul_mod] at hrem
    have hab : a % 3 < 3 := Nat.mod_lt a (by decide)
    have hcases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases hcases with h | h | h <;> norm_num [h] at hrem
  refine ⟨fun c hc1 hcL =>
    ⟨hsmall c hc1 hcL, hmod c hc1 hcL, hcoprime c hc1 hcL,
      hnonsquare c hc1 hcL⟩, ?_⟩
  intro c hc d hd hcd
  by_contra hnot
  obtain ⟨p, hp, hpc, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
  have hLp : L < p := by
    by_contra hle
    exact hsmall c hc.1 hc.2 p hp (by omega) hpc
  have hcmod : (N + 1) % p = c := by
    calc
      (N + 1) % p = (c * r c + c) % p := by
        rw [hfactor c hc.1 hc.2, Nat.mul_add, Nat.mul_one]
      _ = c := by
        simp only [Nat.add_mod,
          Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hpc c),
          Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (hc.2.trans_lt hLp)]
  have hdmod : (N + 1) % p = d := by
    calc
      (N + 1) % p = (d * r d + d) % p := by
        rw [hfactor d hd.1 hd.2, Nat.mul_add, Nat.mul_one]
      _ = d := by
        simp only [Nat.add_mod,
          Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hpd d),
          Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (hd.2.trans_lt hLp)]
  exact hcd (hcmod.symm.trans hdmod)

/-- Moving the endpoint cannot put a term `4 * x^4` anywhere inside an aligned
window. This excludes every translation retaining that square central term. -/
theorem not_translated_fourth_power (N L : ℕ) (r : ℕ → ℕ) (hL : 3 ≤ L)
    (hfactor : ∀ c : ℕ, 1 ≤ c → c ≤ L → N + 1 = c * (r c + 1))
    (halign : ∀ c : ℕ, 1 ≤ c → c ≤ L →
      ∀ p : ℕ, p.Prime → p ≤ L → p * c ∣ N + 1) :
    ∀ j : ℕ, j < L → ∀ x : ℕ, N ≠ 4 * x ^ 4 + j := by
  intro j hj x heq
  have hns := ((obstruction N L r hL hfactor halign).1
    (j + 1) (by omega) (by omega)).2.2.2
  apply hns
  refine ⟨2 * x ^ 2, ?_⟩
  have hterm : N + 1 - (j + 1) = 4 * x ^ 4 := by omega
  rw [hterm]
  ring

end Research.Erdos396.AlignedWindow

namespace Research.Erdos396.MersenneAlignedWindow

/-- Exact factorial-modulus alignment forces rough, pairwise-coprime normalized
factors and excludes every square term, including every translated `4 * x^4`. -/
theorem exact_route_obstruction (N L s : ℕ) (hL : 3 ≤ L)
    (hbudget : s - 1 ≤ L.factorial.factorization 2)
    (hbinary : L < 2 ^ (L.factorial.factorization 2 - (s - 1)))
    (halign : (L.factorial / 2 ^ (s - 1) *
      ∏ p ∈ (Finset.Ioc (L / 2) L).filter Nat.Prime, p) ∣ N + 1) :
    (∀ c : ℕ, 1 ≤ c → c ≤ L →
      (∀ p : ℕ, p.Prime → p ≤ L → ¬ p ∣ ((N + 1) / c - 1)) ∧
      ((N + 1) / c - 1) % 3 = 2 ∧
      c.Coprime ((N + 1) / c - 1) ∧ ¬ IsSquare (N + 1 - c)) ∧
    (Set.Icc 1 L).Pairwise
      (fun c d => ((N + 1) / c - 1).Coprime ((N + 1) / d - 1)) ∧
    (∀ j : ℕ, j < L → ∀ x : ℕ, N ≠ 4 * x ^ 4 + j) := by
  have hdepth :=
    _root_.Research.Erdos396.MersenneAlignmentDepth.prime_power_depth
      N L s hbudget hbinary halign
  obtain ⟨hfactor, hsmall⟩ :=
    _root_.Research.Erdos396.AlignedWindowDepth.normalized_alignment N L hL hdepth
  have hobs := _root_.Research.Erdos396.AlignedWindow.obstruction
    N L (fun c => (N + 1) / c - 1) hL hfactor hsmall
  exact ⟨hobs.1, hobs.2,
    _root_.Research.Erdos396.AlignedWindow.not_translated_fourth_power
      N L (fun c => (N + 1) / c - 1) hL hfactor hsmall⟩

end Research.Erdos396.MersenneAlignedWindow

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

/-!
# A paid aligned window has at least twice its width in distinct large primes

The normalized factors are rough and pairwise coprime. A factor with only one
distinct prime divisor would be a pure prime power, excluded by full payment.
We count the resulting disjoint finite sets of prime divisors. This formalizes
the previously established ordinary obstruction; it constructs no endpoint.
Only the final whole-window cardinality statement is selected for checking.
-/

namespace Research.Erdos396.AlignedLargePrimeCount

open scoped BigOperators

/-- Every fully paid window under the actual reduced-factorial alignment has
at least 2*L distinct prime divisors greater than L. -/
theorem many_large_prime_divisors (N L s : ℕ)
    (hL : 19 ≤ L) (hN : L ≤ N)
    (hbudget : s - 1 ≤ L.factorial.factorization 2)
    (hbinary : L < 2 ^ (L.factorial.factorization 2 - (s - 1)))
    (halign : (L.factorial / 2 ^ (s - 1) *
      ∏ p ∈ (Finset.Ioc (L / 2) L).filter Nat.Prime, p) ∣ N + 1)
    (hwhole : N.descFactorial L ∣ N.centralBinom) :
    2 * L ≤ ((N.descFactorial L).primeFactors.filter (fun p => L < p)).card := by
  classical
  let r : ℕ → ℕ := fun c => (N + 1) / c - 1
  have hL3 : 3 ≤ L := by omega
  have hdepth := Research.Erdos396.MersenneAlignmentDepth.prime_power_depth
    N L s hbudget hbinary halign
  obtain ⟨hfactor, hsmall⟩ :=
    Research.Erdos396.AlignedWindowDepth.normalized_alignment N L hL3 hdepth
  have hobs := Research.Erdos396.AlignedWindow.obstruction
    N L r hL3 hfactor hsmall
  have hterm (c : ℕ) (hc1 : 1 ≤ c) (hcL : c ≤ L) :
      N + 1 - c = c * r c := by
    rw [hfactor c hc1 hcL, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
  have hlarge (c : ℕ) (hc1 : 1 ≤ c) (hcL : c ≤ L)
      (p : ℕ) (hpmem : p ∈ (r c).primeFactors) : L < p := by
    obtain ⟨hp, hpd, _⟩ := Nat.mem_primeFactors.mp hpmem
    by_contra hnot
    exact (hobs.1 c hc1 hcL).1 p hp (by omega) hpd
  have htwo (c : ℕ) (hc1 : 1 ≤ c) (hcL : c ≤ L) :
      2 ≤ (r c).primeFactors.card := by
    have hr2 : 2 ≤ r c := by
      have hmod := (hobs.1 c hc1 hcL).2.1
      have hle := Nat.mod_le (r c) 3
      omega
    have hnonempty : (r c).primeFactors.Nonempty :=
      Nat.nonempty_primeFactors.mpr (by omega)
    have hpos : 0 < (r c).primeFactors.card := Finset.card_pos.mpr hnonempty
    by_contra hnot
    have hcard : (r c).primeFactors.card = 1 := by omega
    obtain ⟨p, hsingleton⟩ := Finset.card_eq_one.mp hcard
    have hpmem : p ∈ (r c).primeFactors := by
      rw [hsingleton]
      exact Finset.mem_singleton_self p
    obtain ⟨hp, hpd, hrnz⟩ := Nat.mem_primeFactors.mp hpmem
    have hLp : L < p := hlarge c hc1 hcL p hpmem
    have hpow : r c = p ^ (r c).primeFactorsList.length := by
      apply Nat.eq_prime_pow_of_unique_prime_dvd hrnz
      intro d hd hdd
      have hdmem : d ∈ (r c).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hd, hdd, hrnz⟩
      rw [hsingleton] at hdmem
      exact Finset.mem_singleton.mp hdmem
    have hpterm : N + 1 - c = c * p ^ (r c).primeFactorsList.length := by
      calc
        N + 1 - c = c * r c := hterm c hc1 hcL
        _ = c * p ^ (r c).primeFactorsList.length :=
          congrArg (fun x : ℕ => c * x) hpow
    exact (Research.Erdos396.AlignedPrimePowerExclusion.no_normalized_prime_power
      hL hN hdepth hc1 hcL hp hLp hpterm) hwhole
  let F : ℕ → Finset ℕ := fun j => (r (j + 1)).primeFactors
  have hdisjoint : (↑(Finset.range L) : Set ℕ).PairwiseDisjoint F := by
    intro i hi j hj hij
    have hiL : i < L := Finset.mem_range.mp hi
    have hjL : j < L := Finset.mem_range.mp hj
    have hiIcc : i + 1 ∈ Set.Icc 1 L := ⟨by omega, by omega⟩
    have hjIcc : j + 1 ∈ Set.Icc 1 L := ⟨by omega, by omega⟩
    exact (hobs.2 hiIcc hjIcc (by omega)).disjoint_primeFactors
  have hcount : 2 * L ≤ ((Finset.range L).biUnion F).card := by
    calc
      2 * L = ∑ _j ∈ Finset.range L, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ j ∈ Finset.range L, (F j).card := by
        apply Finset.sum_le_sum
        intro j hj
        have hjL : j < L := Finset.mem_range.mp hj
        exact htwo (j + 1) (by omega) (by omega)
      _ = ((Finset.range L).biUnion F).card := (Finset.card_biUnion hdisjoint).symm
  have hwindow_ne_zero : N.descFactorial L ≠ 0 := by
    rw [Nat.descFactorial_eq_prod_range]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hjL : j < L := Finset.mem_range.mp hj
    omega
  have hsubset : (Finset.range L).biUnion F ⊆
      (N.descFactorial L).primeFactors.filter (fun p => L < p) := by
    intro p hpmem
    obtain ⟨j, hj, hpF⟩ := Finset.mem_biUnion.mp hpmem
    have hjL : j < L := Finset.mem_range.mp hj
    have hc1 : 1 ≤ j + 1 := by omega
    have hcL : j + 1 ≤ L := by omega
    have hpnormalized : p ∈ (r (j + 1)).primeFactors := hpF
    obtain ⟨hp, hpd, _⟩ := Nat.mem_primeFactors.mp hpnormalized
    have hLp : L < p := hlarge (j + 1) hc1 hcL p hpnormalized
    have hnormalized_term : r (j + 1) ∣ N - j := by
      have hshift : N + 1 - (j + 1) = N - j := by omega
      rw [← hshift, hterm (j + 1) hc1 hcL]
      exact Nat.dvd_mul_left (r (j + 1)) (j + 1)
    have hterm_window : N - j ∣ N.descFactorial L := by
      rw [Nat.descFactorial_eq_prod_range]
      exact Finset.dvd_prod_of_mem _ hj
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr
        ⟨hp, (hpd.trans hnormalized_term).trans hterm_window, hwindow_ne_zero⟩, hLp⟩
  exact hcount.trans (Finset.card_le_card hsubset)

end Research.Erdos396.AlignedLargePrimeCount


open scoped BigOperators

namespace Research.Erdos396.AlignedLargePrimeCount.Guards

theorem many_large_prime_divisors : ∀ (N L s : ℕ),
    19 ≤ L → L ≤ N →
    s - 1 ≤ L.factorial.factorization 2 →
    L < 2 ^ (L.factorial.factorization 2 - (s - 1)) →
    (L.factorial / 2 ^ (s - 1) *
      ∏ p ∈ (Finset.Ioc (L / 2) L).filter Nat.Prime, p) ∣ N + 1 →
    N.descFactorial L ∣ N.centralBinom →
    2 * L ≤ ((N.descFactorial L).primeFactors.filter (fun p => L < p)).card :=
  _root_.Research.Erdos396.AlignedLargePrimeCount.many_large_prime_divisors

end Research.Erdos396.AlignedLargePrimeCount.Guards


#print axioms _root_.Research.Erdos396.AlignedLargePrimeCount.many_large_prime_divisors
#print axioms _root_.Research.Erdos396.AlignedLargePrimeCount.Guards.many_large_prime_divisors
