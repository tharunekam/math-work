import OMAStatements.S_mse_3336724
import Mathlib.FieldTheory.Finite.Basic

namespace MathFleet.W864

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

private theorem prime_obstruction (p q u l m : ℕ) (hp : 0 < p) (hl : l.Prime)
    (hl2 : ¬ l ∣ 2) (hbase : (2 : ZMod p) ^ (q * 4) = -1)
    (hcycle : ((3 : ZMod p) ^ u) ^ l = 1) (hnon : (3 : ZMod p) ^ u ≠ 1) :
    ¬ (3 ^ ((2 ^ (q * (2*m+1))) ^ 4) ≡ 1 [MOD (2 ^ (q * (2*m+1))) ^ 4 + 1]) := by
  intro pass
  letI : NeZero p := ⟨hp.ne'⟩
  let r := q * (2*m+1)
  let z : ZMod p := (3 : ZMod p) ^ u
  have at_modulus : (((2 ^ r) ^ 4 + 1 : ℕ) : ZMod p) = 0 := by
    push_cast
    rw [← pow_mul, show r*4 = (q*4)*(2*m+1) by dsimp [r]; ring, pow_mul, hbase]
    rw [pow_add, pow_mul]
    simp
  have hd : p ∣ (2 ^ r) ^ 4 + 1 := Nat.modEq_zero_iff_dvd.mp
    ((ZMod.natCast_eq_natCast_iff _ 0 p).mp (by simpa using at_modulus))
  have reduced := Nat.ModEq.of_dvd hd pass
  have three : (3 : ZMod p) ^ ((2 ^ r) ^ 4) = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ p).mpr reduced
  have annihilates : z ^ ((2 ^ r) ^ 4) = 1 := by
    dsimp [z]
    rw [← pow_mul, Nat.mul_comm u, pow_mul, three, one_pow]
  have do1 : orderOf z ∣ l := orderOf_dvd_iff_pow_eq_one.mpr hcycle
  have do2 : orderOf z ∣ (2 ^ r) ^ 4 := orderOf_dvd_iff_pow_eq_one.mpr annihilates
  rcases (Nat.dvd_prime hl).mp do1 with h | h
  · exact hnon (orderOf_eq_one_iff.mp h)
  · rw [h] at do2
    exact hl2 (hl.dvd_of_dvd_pow (hl.dvd_of_dvd_pow do2))

/-- Three infinite families of exponents of the base two are excluded by explicit local witnesses. -/
theorem three_dyadic_exponent_obstructions :
    ∀ m : ℕ, ∀ q : ℕ, q ∈ ([3,5,11] : List ℕ) →
      ¬ (3 ^ ((2 ^ (q * (2*m+1))) ^ 4) ≡ 1 [MOD (2 ^ (q * (2*m+1))) ^ 4 + 1]) := by
  intro m q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact prime_obstruction 241 3 80 3 m (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact prime_obstruction 61681 5 20560 3 m (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact prime_obstruction 353 11 32 11 m (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)

end MathFleet.W864
