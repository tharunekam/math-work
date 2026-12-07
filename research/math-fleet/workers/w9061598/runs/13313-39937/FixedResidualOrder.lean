import Mathlib.NumberTheory.Fermat

/-! Order restriction for the residual part of the marked 3328th layer.
The square-root step uses Mathlib's two-supplement to quadratic reciprocity,
as in Mathlib's proof of the shape of prime divisors of Fermat numbers. -/

namespace E1052ResidualOrder

private abbrev C : ℕ :=
  (2 ^ 3328 + 1) / ((2 ^ 256 + 1) * 13313 * 39937)

private theorem possible_orders (d : ℕ) (hd : d ∣ 13312) :
    d = 13312 ∨ d ∣ 6656 ∨ d ∣ 1024 := by
  have table : ∀ z : Fin 13313, z.val ∣ 13312 →
      z.val = 13312 ∨ z.val ∣ 6656 ∨ z.val ∣ 1024 := by decide +kernel
  have bound := Nat.le_of_dvd (by decide : 0 < 13312) hd
  exact table ⟨d, by omega⟩ hd

/-- Every prime factor of the residual cyclotomic cofactor is one modulo 13,312. -/
theorem prime_congruence {q : ℕ} (hq : q.Prime) (hC : q ∣ C) : q % 13312 = 1 := by
  have hq2 : q ≠ 2 := by
    intro eq
    subst q
    exact (by decide +kernel : ¬ 2 ∣ C) hC
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (2 < q) := ⟨lt_of_le_of_ne hq.two_le hq2.symm⟩
  have hfull : q ∣ (2 ^ 3328 + 1 : ℕ) :=
    hC.trans (by decide +kernel : C ∣ (2 ^ 3328 + 1 : ℕ))
  have hpow : q ∣ ((2 : ℕ) ^ 13) ^ (2 ^ 8) + 1 := by
    simpa only [← pow_mul] using hfull
  obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hq hq2 hpow
  have hk' : q = k * 512 + 1 := hk
  have h8 : q % 8 = 1 := by omega
  obtain ⟨u, hu⟩ := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inl h8)
  have hs : u ^ 2 = (2 : ZMod q) := (sq u).trans hu.symm
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro he
    have hh : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp he
    exact (not_lt_of_ge (Nat.le_of_dvd (by decide : 0 < 2) hh)) (Fact.out : 2 < q)
  have hu0 : u ≠ 0 := by
    intro he
    apply htwo
    rw [← hs, he, zero_pow (by decide : 2 ≠ 0)]
  have hm : (2 : ZMod q) ^ 3328 = -1 := by
    apply eq_neg_iff_add_eq_zero.mpr
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hfull
  have hu1 : u ^ 6656 = -1 := by
    calc u ^ 6656 = (u ^ 2) ^ 3328 := (pow_mul u 2 3328)
         _ = -1 := by rw [hs, hm]
  have hu2 : u ^ 13312 = 1 := by
    calc u ^ 13312 = (u ^ 6656) ^ 2 := (pow_mul u 6656 2)
         _ = 1 := by rw [hu1, neg_one_sq]
  have hrest : (2 : ZMod q) ^ 512 ≠ 1 := by
    intro eq
    have hle : 1 ≤ (2 : ℕ) ^ 512 :=
      Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
    have he : ((2 ^ 512 - 1 : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, eq, sub_self]
    have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp he
    have both := Nat.dvd_gcd hC hdiv
    rw [show Nat.gcd C (2 ^ 512 - 1) = 1 by decide +kernel] at both
    exact hq.not_dvd_one both
  have ord : orderOf u = 13312 := by
    rcases possible_orders _ (orderOf_dvd_of_pow_eq_one hu2) with eq | h | h
    · exact eq
    · exact False.elim (neg_one_ne_one (hu1.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h)))
    · apply False.elim
      apply hrest
      rw [← hs, ← pow_mul]
      exact orderOf_dvd_iff_pow_eq_one.mp h
  have ho := ZMod.orderOf_dvd_card_sub_one hu0
  rw [ord] at ho
  omega

end E1052ResidualOrder
