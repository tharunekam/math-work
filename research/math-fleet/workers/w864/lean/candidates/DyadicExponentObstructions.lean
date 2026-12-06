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

private theorem residue_even {M : Type*} [Monoid M] {a v z : M} {k : ℕ}
    (h : a ^ k = v) (hm : v * v = z) : a ^ (k + k) = z := by
  simpa only [pow_add, h] using hm

private theorem residue_odd {M : Type*} [Monoid M] {a v z : M} {k : ℕ}
    (h : a ^ k = v) (hm : v * v * a = z) : a ^ (k + k + 1) = z := by
  simpa only [pow_add, pow_one, h] using hm

private theorem three_pow_20560 : (3 : ZMod 61681) ^ 20560 = 42288 := by
  have h1 : (3 : ZMod 61681) ^ 1 = 3 := by decide
  have h2 : (3 : ZMod 61681) ^ 2 = 9 := residue_even h1 (by decide)
  have h5 : (3 : ZMod 61681) ^ 5 = 243 := residue_odd h2 (by decide)
  have h10 : (3 : ZMod 61681) ^ 10 = 59049 := residue_even h5 (by decide)
  have h20 : (3 : ZMod 61681) ^ 20 = 19152 := residue_even h10 (by decide)
  have h40 : (3 : ZMod 61681) ^ 40 = 43878 := residue_even h20 (by decide)
  have h80 : (3 : ZMod 61681) ^ 80 = 29831 := residue_even h40 (by decide)
  have h160 : (3 : ZMod 61681) ^ 160 = 16774 := residue_even h80 (by decide)
  have h321 : (3 : ZMod 61681) ^ 321 = 58424 := residue_odd h160 (by decide)
  have h642 : (3 : ZMod 61681) ^ 642 = 60598 := residue_even h321 (by decide)
  have h1285 : (3 : ZMod 61681) ^ 1285 = 2850 := residue_odd h642 (by decide)
  have h2570 : (3 : ZMod 61681) ^ 2570 = 42289 := residue_even h1285 (by decide)
  have h5140 : (3 : ZMod 61681) ^ 5140 = 42288 := residue_even h2570 (by decide)
  have h10280 : (3 : ZMod 61681) ^ 10280 = 19392 := residue_even h5140 (by decide)
  have h20560 : (3 : ZMod 61681) ^ 20560 = 42288 := residue_even h10280 (by decide)
  exact h20560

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
      (by decide) (by rw [three_pow_20560]; decide) (by rw [three_pow_20560]; decide)
  · exact prime_obstruction 353 11 32 11 m (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)

end MathFleet.W864
