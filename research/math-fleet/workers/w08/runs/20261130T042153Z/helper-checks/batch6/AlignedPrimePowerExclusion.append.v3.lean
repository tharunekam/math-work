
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
