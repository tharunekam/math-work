import Mathlib.NumberTheory.SumTwoSquares

/-! A square-root cutoff for obstructions to a fixed offset on the primitive 7 mod 8 stratum. -/
namespace SunPrimitiveObstructions

def Norm (r : ℕ) : Prop := ∃ x y : ℕ, r = x^2 + y^2

/-- A prime at which the binary norm condition fails. -/
def Obstructs (p r : ℕ) : Prop :=
  p ∈ r.primeFactors ∧ p % 4 = 3 ∧ ¬ Even (padicValNat p r)

private theorem bad_prime {r : ℕ} (h : ¬ Norm r) : ∃ p, Obstructs p r := by
  classical
  change ¬ (∃ x y : ℕ, r = x^2 + y^2) at h
  rw [Nat.eq_sq_add_sq_iff] at h
  push_neg at h
  simpa [Obstructs, Nat.not_even_iff_odd] using h

private theorem not_norm_three {r : ℕ} (h : r % 4 = 3) : ¬ Norm r := by
  rintro ⟨x, y, rfl⟩
  have s (k : ℕ) : k^2 % 4 = 0 ∨ k^2 % 4 = 1 := by
    rw [Nat.pow_mod]
    have hk := Nat.mod_lt k (by decide : 0 < 4)
    interval_cases k % 4 <;> decide
  rw [Nat.add_mod] at h
  rcases s x with hx | hx <;> rcases s y with hy | hy <;> omega

/-- In a positive number equal to 1 modulo 4, a single odd inert valuation forces a second. -/
theorem companion {r p : ℕ} (hr : r % 4 = 1) (hp : Obstructs p r) :
    ∃ q, q ≠ p ∧ Obstructs q r ∧ p*q ∣ r := by
  obtain ⟨hpr, hp4, hodd⟩ := hp
  have pp := Nat.prime_of_mem_primeFactors hpr
  haveI : Fact p.Prime := ⟨pp⟩
  have r0 : r ≠ 0 := by omega
  obtain ⟨k, t, ht, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd r0 p pp.ne_one
  have t0 : t ≠ 0 := by rintro rfl; simp at ht
  have k_eq : padicValNat p r = k := by
    rw [he, padicValNat.mul (pow_ne_zero _ pp.ne_zero) t0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd ht, add_zero]
  rw [k_eq] at hodd
  have hk := Nat.not_even_iff_odd.mp hodd
  obtain ⟨j, hj⟩ := hk
  have pk : p^k % 4 = 3 := by
    rw [hj, pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod (p^2), Nat.pow_mod p, hp4]
    norm_num
  have ht4 : t % 4 = 3 := by
    rw [he, Nat.mul_mod, pk] at hr
    omega
  obtain ⟨q, hq, hq4, hqe⟩ := bad_prime (not_norm_three ht4)
  have hqt := Nat.dvd_of_mem_primeFactors hq
  have hne : q ≠ p := by rintro rfl; exact ht hqt
  have qp := Nat.prime_of_mem_primeFactors hq
  haveI : Fact q.Prime := ⟨qp⟩
  have qnd : ¬ q ∣ p := fun h => hne ((Nat.prime_dvd_prime_iff_eq qp pp).mp h)
  have hval : padicValNat q r = padicValNat q t := by
    rw [he, padicValNat.mul (pow_ne_zero _ pp.ne_zero) t0, padicValNat.pow,
      padicValNat.eq_zero_of_not_dvd qnd, mul_zero, zero_add]
  have pd : p ∣ p^k := by
    apply dvd_pow_self
    omega
  refine ⟨q, hne, ⟨Nat.mem_primeFactors.mpr ⟨qp, he ▸ dvd_mul_of_dvd_right hqt _, r0⟩,
    hq4, hval ▸ hqe⟩, ?_⟩
  rw [he]
  exact Nat.mul_dvd_mul pd hqt

/-- It suffices to inspect inert primes strictly below the square root. -/
theorem norm_iff_small {r : ℕ} (hr : r % 4 = 1) :
    Norm r ↔ ∀ p, p*p < r → ¬ Obstructs p r := by
  constructor
  · intro h p _ hp
    exact hp.2.2 (Nat.eq_sq_add_sq_iff.mp h p hp.1 hp.2.1)
  · intro h
    by_contra hn
    obtain ⟨p, hp⟩ := bad_prime hn
    obtain ⟨q, hne, hq, hd⟩ := companion hr hp
    have hle := Nat.le_of_dvd (by omega : 0 < r) hd
    have pp := (Nat.prime_of_mem_primeFactors hp.1).pos
    have qp := (Nat.prime_of_mem_primeFactors hq.1).pos
    rcases lt_or_gt_of_ne hne with hqp | hpq
    · exact h q (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hqp qp) hle) hq
    · exact h p (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hpq pp) hle) hp

end SunPrimitiveObstructions
