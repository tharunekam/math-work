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
An arbitrary-height family of exactly aligned local payments at the prime 23.

The preceding checked BoundaryCarry prefix is reused without any byte changes.
The construction appends base-23 digits equal to 22 to a fixed seed. Euler's
totient theorem supplies periodic shifts symbolically, preserving the actual
width-19 Mersenne modulus. No astronomical literal power is evaluated.

The public theorem asserts local payment at 23 and failure of its squared-size
bound for unbounded endpoints and valuations. It does not assert full-window
divisibility or settle the original existential problem.
-/

namespace Research.Erdos396.AlignedLocalThresholdFamily

open Research.Erdos396.BoundaryCarry

private abbrev modulus : ℕ := 2743489034562276000
private abbrev seed : ℕ := 1800318514976012164504501

private def coefficient (t : ℕ) : ℕ := 23 ^ t * seed + (23 ^ t - 1)
private def endpoint (t : ℕ) : ℕ := 23 ^ (19 + t) * coefficient t + 12

private theorem seed_valuation : seed.centralBinom.factorization 23 = 18 := by
  have hp : Nat.Prime 23 := by norm_num
  have hb : Nat.log 23 (seed + seed) < 19 :=
    Nat.log_lt_of_lt_pow (by norm_num [seed]) (by norm_num [seed])
  have hc : (Finset.Ico 1 19).filter
      (fun i : ℕ => 23 ^ i ≤ seed % 23 ^ i + seed % 23 ^ i) =
      Finset.Ico 1 19 := by decide
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp hb, hc]
  decide

private theorem low_valuation : (12 : ℕ).centralBinom.factorization 23 = 1 := by
  have hp : Nat.Prime 23 := by norm_num
  have hb : Nat.log 23 (12 + 12) < 2 :=
    Nat.log_lt_of_lt_pow (by norm_num) (by norm_num)
  have hc : (Finset.Ico 1 2).filter
      (fun i : ℕ => 23 ^ i ≤ 12 % 23 ^ i + 12 % 23 ^ i) =
      Finset.Ico 1 2 := by decide
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp hb, hc]
  decide

private theorem seed_double_valuation : (2 * seed + 1).factorization 23 = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  norm_num [seed]

private theorem predecessor_power_valuation (t : ℕ) :
    ((23 : ℕ) ^ t - 1).centralBinom.factorization 23 = t := by
  have hp : Nat.Prime 23 := by norm_num
  by_cases ht : t = 0
  · subst t
    norm_num
  · have hpower : (23 : ℕ) ≤ 23 ^ t := by
      simpa only [pow_one] using
        (Nat.pow_le_pow_right (by decide : 0 < (23 : ℕ)) (show 1 ≤ t by omega))
    have hsucc : (23 : ℕ) ^ t - 1 + 1 = 23 ^ t := by omega
    have hdiv : (23 : ℕ) ^ t ∣ (23 ^ t - 1).centralBinom := by
      have h := Nat.succ_dvd_centralBinom ((23 : ℕ) ^ t - 1)
      rwa [hsucc] at h
    have hlo : t ≤ ((23 : ℕ) ^ t - 1).centralBinom.factorization 23 :=
      (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mp hdiv
    have hlog : Nat.log 23 (2 * ((23 : ℕ) ^ t - 1)) < t + 1 :=
      Nat.log_lt_of_lt_pow (by omega) (by rw [pow_succ]; omega)
    have hupper : ((23 : ℕ) ^ t - 1).centralBinom.factorization 23 ≤
        Nat.log 23 (2 * ((23 : ℕ) ^ t - 1)) := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      exact Nat.factorization_choose_le_log
    omega

private theorem coefficient_pos (t : ℕ) : 0 < coefficient t := by
  have hmul : 0 < (23 : ℕ) ^ t * seed :=
    mul_pos (pow_pos (by decide) _) (by norm_num [seed])
  unfold coefficient
  exact hmul.trans_le (Nat.le_add_right _ _)

private theorem coefficient_succ (t : ℕ) :
    coefficient t + 1 = 23 ^ t * (seed + 1) := by
  have hpos : 0 < (23 : ℕ) ^ t := pow_pos (by decide) _
  have hpred : (23 : ℕ) ^ t - 1 + 1 = 23 ^ t := by omega
  rw [coefficient, Nat.add_assoc, hpred]
  ring

private theorem coefficient_unit (t : ℕ) : ¬ 23 ∣ coefficient t := by
  by_cases ht : t = 0
  · subst t
    norm_num [coefficient, seed]
  · intro hdiv
    have hpow : (23 : ℕ) ∣ 23 ^ t := dvd_pow_self 23 ht
    have hplus : (23 : ℕ) ∣ coefficient t + 1 := by
      rw [coefficient_succ]
      exact hpow.mul_right (seed + 1)
    have hone : (23 : ℕ) ∣ 1 := (Nat.dvd_add_iff_right hdiv).mpr hplus
    norm_num at hone

private theorem coefficient_valuation (t : ℕ) :
    (coefficient t).centralBinom.factorization 23 = t + 18 := by
  have hp : Nat.Prime 23 := by norm_num
  have hpos : 0 < (23 : ℕ) ^ t := pow_pos (by decide) _
  have h := centralBinom_block_valuation (p := 23) (e := t) (q := seed)
    (j := 23 ^ t - 1) hp (by omega)
  rw [predecessor_power_valuation t, seed_valuation, seed_double_valuation,
    Nat.mul_zero, Nat.add_zero] at h
  exact h

private theorem coefficient_lt (t : ℕ) : coefficient t < 23 ^ (18 + t) := by
  have hstep : seed + 1 ≤ (23 : ℕ) ^ 18 := by norm_num [seed]
  have hstrict : coefficient t < 23 ^ t * (seed + 1) := by
    have h := coefficient_succ t
    omega
  calc
    coefficient t < 23 ^ t * (seed + 1) := hstrict
    _ ≤ 23 ^ t * 23 ^ 18 := Nat.mul_le_mul_left _ hstep
    _ = 23 ^ (18 + t) := by rw [← pow_add, Nat.add_comm t 18]

private theorem coefficient_mod (t : ℕ)
    (hperiod : (23 : ℕ) ^ t ≡ 1 [MOD modulus]) :
    coefficient t ≡ seed [MOD modulus] := by
  apply Nat.ModEq.add_right_cancel' 1
  rw [coefficient_succ]
  simpa only [one_mul] using hperiod.mul (Nat.ModEq.refl (seed + 1))

private theorem endpoint_alignment (t : ℕ)
    (hperiod : (23 : ℕ) ^ t ≡ 1 [MOD modulus]) : modulus ∣ endpoint t + 1 := by
  have hpow : (23 : ℕ) ^ (19 + t) ≡ 23 ^ 19 [MOD modulus] := by
    rw [pow_add]
    simpa only [mul_one] using (Nat.ModEq.refl ((23 : ℕ) ^ 19)).mul hperiod
  have hn : endpoint t ≡ 23 ^ 19 * seed + 12 [MOD modulus] :=
    (hpow.mul (coefficient_mod t hperiod)).add (Nat.ModEq.refl 12)
  have hbase : modulus ∣ 23 ^ 19 * seed + 12 + 1 := by
    refine ⟨48963787397104921106123547246600, ?_⟩
    norm_num [modulus, seed]
  exact Nat.modEq_zero_iff_dvd.mp
    ((hn.add (Nat.ModEq.refl 1)).trans (Nat.modEq_zero_iff_dvd.mpr hbase))

private theorem endpoint_binomial_valuation (t : ℕ) :
    (endpoint t).centralBinom.factorization 23 = 19 + t := by
  have hp : Nat.Prime 23 := by norm_num
  have hpow : (23 : ℕ) ^ 2 ≤ 23 ^ (19 + t) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hbig : 24 < (23 : ℕ) ^ (19 + t) :=
    lt_of_lt_of_le (by norm_num) hpow
  have hdiv : 2 * 12 / (23 : ℕ) ^ (19 + t) = 0 := Nat.div_eq_of_lt hbig
  have h := centralBinom_block_valuation (p := 23) (e := 19 + t)
    (q := coefficient t) (j := 12) hp (by omega)
  rw [low_valuation, coefficient_valuation t, hdiv, Nat.zero_mul, Nat.add_zero] at h
  change (endpoint t).centralBinom.factorization 23 = 1 + (t + 18) at h
  omega

private theorem window_valuation_of_block (e q : ℕ) (he : 1 ≤ e) (hq : 0 < q)
    (hunit : ¬ 23 ∣ q) :
    (((23 : ℕ) ^ e * q + 12).descFactorial 19).factorization 23 = e := by
  let N : ℕ := 23 ^ e * q + 12
  have hpower : (23 : ℕ) ≤ 23 ^ e := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by decide : 0 < (23 : ℕ)) he)
  have hmul : (23 : ℕ) ^ e ≤ 23 ^ e * q := by
    simpa only [mul_one] using
      (Nat.mul_le_mul_left ((23 : ℕ) ^ e) (show 1 ≤ q by omega))
  have hN : 19 ≤ N := by dsimp [N]; omega
  have hpowdvd : (23 : ℕ) ∣ 23 ^ e := dvd_pow_self 23 (by omega)
  have hNmod : N % 23 = 12 := by
    dsimp [N]
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (hpowdvd.mul_right q)]
  change (N.descFactorial 19).factorization 23 = e
  rw [Nat.descFactorial_eq_prod_range,
    Nat.factorization_prod (fun i hi => by
      have hi19 := Finset.mem_range.mp hi
      omega), Finsupp.finsetSum_apply]
  calc
    (∑ i ∈ Finset.range 19, (N - i).factorization 23) = (N - 12).factorization 23 := by
      refine Finset.sum_eq_single 12 ?_ ?_
      · intro i hi hine
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hdiv
        have hi19 := Finset.mem_range.mp hi
        have hsum : N - i + i = N := Nat.sub_add_cancel (by omega)
        have hmod := congrArg (fun x : ℕ => x % 23) hsum
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, Nat.zero_add,
          Nat.mod_mod, Nat.mod_eq_of_lt (by omega : i < 23), hNmod] at hmod
        exact hine hmod
      · intro hnot
        exact (hnot (Finset.mem_range.mpr (by decide : (12 : ℕ) < 19))).elim
    _ = e := by
      have hshift : N - 12 = 23 ^ e * q := by dsimp [N]; omega
      rw [hshift, Nat.factorization_mul (pow_ne_zero _ (by decide : (23 : ℕ) ≠ 0))
        (Nat.ne_of_gt hq), Finsupp.add_apply,
        Nat.factorization_pow_self (by norm_num : Nat.Prime 23),
        Nat.factorization_eq_zero_of_not_dvd hunit, Nat.add_zero]

private theorem endpoint_window_valuation (t : ℕ) :
    ((endpoint t).descFactorial 19).factorization 23 = 19 + t :=
  window_valuation_of_block (19 + t) (coefficient t) (by omega)
    (coefficient_pos t) (coefficient_unit t)

private theorem self_le_power (e : ℕ) : e ≤ (23 : ℕ) ^ e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    rw [pow_succ]
    have hpos : 0 < (23 : ℕ) ^ e := pow_pos (by decide) _
    omega

private theorem endpoint_height (t : ℕ) : 19 + t ≤ endpoint t := by
  have hpower := self_le_power (19 + t)
  have hcoeff := coefficient_pos t
  have hmul : (23 : ℕ) ^ (19 + t) ≤ 23 ^ (19 + t) * coefficient t := by
    simpa only [mul_one] using
      (Nat.mul_le_mul_left ((23 : ℕ) ^ (19 + t)) (show 1 ≤ coefficient t by omega))
  dsimp [endpoint]
  omega

private theorem endpoint_below_squared_power (t : ℕ) :
    2 * endpoint t < (23 : ℕ) ^ (2 * (19 + t)) := by
  have hcoeff := coefficient_lt t
  have hmul := Nat.mul_le_mul_left ((23 : ℕ) ^ (19 + t))
    (show coefficient t + 1 ≤ 23 ^ (18 + t) by omega)
  have hpow : (23 : ℕ) ^ 2 ≤ 23 ^ (19 + t) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hbig : 12 < (23 : ℕ) ^ (19 + t) := lt_of_lt_of_le (by norm_num) hpow
  have hbound : endpoint t < (23 : ℕ) ^ (19 + t) * 23 ^ (18 + t) := by
    dsimp [endpoint]
    nlinarith only [hmul, hbig]
  have hexp : (23 : ℕ) ^ (2 * (19 + t)) =
      (23 ^ (19 + t) * 23 ^ (18 + t)) * 23 := by
    rw [show 2 * (19 + t) = (19 + t) + (18 + t) + 1 by omega, pow_succ, pow_add]
  rw [hexp]
  omega

/-- Arbitrarily large aligned endpoints have arbitrarily large exact local
payment at 23 while violating its squared-prime-power size bound. -/
theorem arbitrary_height (B : ℕ) :
    ∃ N e : ℕ, B ≤ N ∧ 19 ≤ N ∧ B ≤ e ∧ 19 ≤ e ∧
      (2743489034562276000 : ℕ) ∣ N + 1 ∧
      (N.descFactorial 19).factorization 23 = e ∧
      N.centralBinom.factorization 23 = e ∧ 2 * N < 23 ^ (2 * e) := by
  have hcoprime : Nat.Coprime 23 modulus := by decide
  have hphi : 0 < modulus.totient := Nat.totient_pos.mpr (by norm_num [modulus])
  let t := modulus.totient * B
  have hperiod : (23 : ℕ) ^ t ≡ 1 [MOD modulus] := by
    have h := (Nat.ModEq.pow_totient hcoprime).pow B
    simpa only [t, ← pow_mul, one_pow] using h
  have hBt : B ≤ t := by
    dsimp [t]
    simpa only [one_mul] using
      (Nat.mul_le_mul_right B (show 1 ≤ modulus.totient by omega))
  have hheight := endpoint_height t
  have hBe : B ≤ 19 + t := by omega
  have h19e : 19 ≤ 19 + t := by omega
  exact ⟨endpoint t, 19 + t, hBe.trans hheight, h19e.trans hheight, hBe, h19e,
    endpoint_alignment t hperiod, endpoint_window_valuation t,
    endpoint_binomial_valuation t, endpoint_below_squared_power t⟩

end Research.Erdos396.AlignedLocalThresholdFamily


namespace Research.Erdos396.AlignedLocalThresholdFamily.Guards

theorem arbitrary_height : ∀ B : ℕ,
    ∃ N e : ℕ, B ≤ N ∧ 19 ≤ N ∧ B ≤ e ∧ 19 ≤ e ∧
      (2743489034562276000 : ℕ) ∣ N + 1 ∧
      (N.descFactorial 19).factorization 23 = e ∧
      N.centralBinom.factorization 23 = e ∧ 2 * N < 23 ^ (2 * e) :=
  _root_.Research.Erdos396.AlignedLocalThresholdFamily.arbitrary_height

end Research.Erdos396.AlignedLocalThresholdFamily.Guards


#print axioms _root_.Research.Erdos396.AlignedLocalThresholdFamily.arbitrary_height
#print axioms _root_.Research.Erdos396.AlignedLocalThresholdFamily.Guards.arbitrary_height
