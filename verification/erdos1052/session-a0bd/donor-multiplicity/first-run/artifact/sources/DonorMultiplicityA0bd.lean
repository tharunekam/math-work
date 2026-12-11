import DonorDivisorA0bd
import OddPowerQuotientA0bd
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum

/- Multiplicity of the exceptional prime index in the Erdős 1052 donor case.
Session: sess-20261211-2244-a0bd.
The balance and exceptional-prime obstruction are due to
sess-20261209-0445-5f75. The quotient and prime-factor helpers retain their
original R4 and sess-20261209-0315-6070 attribution in OddPowerQuotientA0bd.
-/

namespace DonorMultiplicityA0bd

/-- In the original donor balance, a prime that is five modulo six cannot
divide the odd exponent twice. The residual support has arbitrary size. -/
theorem exceptional_prime_square_not_dvd
    {a q j b : ℕ} (S : Finset ℕ)
    (ha : Odd a) (hq : q.Prime) (hne : q ≠ 3)
    (pr : ∀ s ∈ S, s.Prime)
    (bal : (2 ^ a + 1) * (∏ s ∈ S, (1 + s)) =
      2 ^ b * q ^ j * (∏ s ∈ S, s)) :
    ∀ p : ℕ, p.Prime → p % 6 = 5 → ¬ p ^ 2 ∣ a := by
  intro p hp hpmod hpsq
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hpa : p ∣ a := (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)).trans hpsq
  have hqcomponent : q ∣ 2 ^ p + 1 := by
    rcases DonorDivisorA0bd.divisor_dichotomy S ha hq hne pr bal p hpa with h | h
    · omega
    · exact h.2.2
  obtain ⟨Q, hQmul⟩ := OddPowerQuotientA0bd.odd_power_factor (x := 2 ^ p) hpodd
  have hthree : 3 ∣ 2 ^ p + 1 :=
    DonorBalance5f75.three_dvd_odd_component hpodd
  have hQmod : Q % 3 = 2 := by
    have hmod := OddPowerQuotientA0bd.quotient_mod_of_dvd hpodd hthree hQmul
    omega
  obtain ⟨r, hr, hrQ, hrmod⟩ := OddPowerQuotientA0bd.prime_two_mod_three hQmod
  have hQdvd : Q ∣ 2 ^ (p ^ 2) + 1 := by
    have hdvd : Q ∣ (2 ^ p) ^ p + 1 :=
      ⟨2 ^ p + 1, hQmul.symm.trans (Nat.mul_comm _ _)⟩
    simpa only [pow_two, pow_mul] using hdvd
  have hcomponent : 2 ^ (p ^ 2) + 1 ∣ 2 ^ a + 1 :=
    DonorBalance5f75.odd_component_dvd ha hpsq
  have hrq : r = q :=
    DonorBalance5f75.exceptional_prime S ha hq hne pr bal r hr hrmod
      (hrQ.trans (hQdvd.trans hcomponent))
  have hqQ : q ∣ Q := hrq ▸ hrQ
  have hQmodq : Q % q = p % q :=
    OddPowerQuotientA0bd.quotient_mod_of_dvd hpodd hqcomponent hQmul
  have hqp : q ∣ p :=
    Nat.dvd_of_mod_eq_zero (hQmodq.symm.trans (Nat.mod_eq_zero_of_dvd hqQ))
  have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
  have hpp : p ∣ 2 ^ p + 1 := hqp_eq ▸ hqcomponent
  letI : Fact p.Prime := ⟨hp⟩
  have hzero : (2 : ZMod p) ^ p + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff (2 ^ p + 1) p).mpr hpp
  have hthreezero : (3 : ZMod p) = 0 := by
    calc
      (3 : ZMod p) = (2 : ZMod p) ^ p + 1 := by rw [ZMod.pow_card]; norm_num
      _ = 0 := hzero
  have hpthree : p ∣ 3 :=
    (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa only [Nat.cast_ofNat] using hthreezero)
  have hp_eq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hpthree
  omega

end DonorMultiplicityA0bd
