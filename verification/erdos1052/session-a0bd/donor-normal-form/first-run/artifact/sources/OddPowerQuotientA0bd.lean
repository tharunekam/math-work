import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-
Odd-power quotients used in the donor multiplicity argument.
Session: sess-20261211-2244-a0bd.

The alternating-sum factorization and its ZMod calculation are extracted from
the private helpers odd_pow_add_one_factor and lte_coprime_odd in the canonical
R4 reduction, reductions/Erdos1052.erdos_1052.R2.H2.R1.H2.R4.lean,
Git blob f7e1afa1db209db34aa8dbc480226de513d3d223. That reduction credits
@lettucrisp, reusing helper proofs from @saientropy, @adammcarter and @Dugongue.
The prime_two_mod_three proof is copied from ResidualOddExponentSieve6070 by
sess-20261209-0315-6070. The public quotient interface below uses cancellation
in the natural numbers before passing to ZMod, so it makes no cancellation
assumption modulo the divisor.
-/

namespace OddPowerQuotientA0bd

/-- The odd-power quotient is natural and equals the alternating integer sum. -/
theorem odd_power_factor_sum {x n : ℕ} (hn : Odd n) :
    ∃ Q : ℕ, (x + 1) * Q = x ^ n + 1 ∧
      (Q : ℤ) = ∑ i ∈ Finset.range n, (-(x : ℤ)) ^ i := by
  let QZ : ℤ := ∑ i ∈ Finset.range n, (-(x : ℤ)) ^ i
  have hgeom : QZ * (-(x : ℤ) - 1) = (-(x : ℤ)) ^ n - 1 :=
    geom_sum_mul (-(x : ℤ)) n
  rw [hn.neg_pow] at hgeom
  have hmulZ : ((x : ℤ) + 1) * QZ = (x : ℤ) ^ n + 1 := by linarith
  have hQZ_nonneg : 0 ≤ QZ := by
    have hx1 : (0 : ℤ) < (x : ℤ) + 1 := by positivity
    have hxn : (0 : ℤ) < (x : ℤ) ^ n + 1 := by positivity
    nlinarith
  refine ⟨QZ.toNat, ?_, Int.toNat_of_nonneg hQZ_nonneg⟩
  have hcast : (QZ.toNat : ℤ) = QZ := Int.toNat_of_nonneg hQZ_nonneg
  have heqZ : (((x + 1) * QZ.toNat : ℕ) : ℤ) = ((x ^ n + 1 : ℕ) : ℤ) := by
    push_cast
    rw [hcast]
    exact hmulZ
  exact Int.ofNat.inj heqZ

/-- Every odd binary sum has a natural quotient by the corresponding linear factor. -/
theorem odd_power_factor {x n : ℕ} (hn : Odd n) :
    ∃ Q : ℕ, (x + 1) * Q = x ^ n + 1 := by
  obtain ⟨Q, hQ, _⟩ := odd_power_factor_sum (x := x) hn
  exact ⟨Q, hQ⟩

/-- Modulo any divisor of `x + 1`, the odd-power quotient is the exponent.
No primality or nonzero-modulus assumption is required. -/
theorem quotient_cast_of_dvd {q x n Q : ℕ} (hn : Odd n)
    (hx : q ∣ x + 1) (hQ : (x + 1) * Q = x ^ n + 1) :
    (Q : ZMod q) = (n : ZMod q) := by
  obtain ⟨Q', hQmul, hQZ⟩ := odd_power_factor_sum (x := x) hn
  have hQQ : Q' = Q :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < x + 1) (hQmul.trans hQ.symm)
  have hQZ' : (Q : ℤ) = ∑ i ∈ Finset.range n, (-(x : ℤ)) ^ i := by
    simpa only [hQQ] using hQZ
  have hxz : (x : ZMod q) = -1 := by
    have h0 : ((x + 1 : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff (x + 1) q).mpr hx
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hz1 : ((Q : ℤ) : ZMod q) =
      ∑ i ∈ Finset.range n, (-(x : ℤ) : ZMod q) ^ i := by
    rw [hQZ']; push_cast; rfl
  have hnegx : (-(x : ℤ) : ZMod q) = 1 := by
    calc
      (-(x : ℤ) : ZMod q) = -((x : ℕ) : ZMod q) := by push_cast; rfl
      _ = -(-1 : ZMod q) := by rw [hxz]
      _ = 1 := neg_neg 1
  simp only [hnegx, one_pow, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] at hz1
  simpa using hz1

/-- Natural-number residue form of the odd-power quotient identity. -/
theorem quotient_mod_of_dvd {q x n Q : ℕ} (hn : Odd n)
    (hx : q ∣ x + 1) (hQ : (x + 1) * Q = x ^ n + 1) :
    Q % q = n % q :=
  (ZMod.natCast_eq_natCast_iff' Q n q).mp (quotient_cast_of_dvd hn hx hQ)

/-- A natural number that is two modulo three has a prime divisor of that residue. -/
theorem prime_two_mod_three {n : ℕ} (h : n % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 3 = 2 := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p hp => exact ⟨p, hp, dvd_refl _, h⟩
  | mul x y ihx ihy =>
    by_cases hx : x % 3 = 2
    · obtain ⟨p, hp, hd, hm⟩ := ihx hx
      exact ⟨p, hp, dvd_mul_of_dvd_left hd y, hm⟩
    have hy : y % 3 = 2 := by
      by_contra hn
      rw [Nat.mul_mod] at h
      rcases (show x % 3 = 0 ∨ x % 3 = 1 by omega) with h₁ | h₁ <;>
        rcases (show y % 3 = 0 ∨ y % 3 = 1 by omega) with h₂ | h₂ <;>
        simp [h₁, h₂] at h
    obtain ⟨p, hp, hd, hm⟩ := ihy hy
    exact ⟨p, hp, dvd_mul_of_dvd_right hd x, hm⟩

end OddPowerQuotientA0bd
