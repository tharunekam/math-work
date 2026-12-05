import Mathlib.Algebra.CharP.Lemmas
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Field.Basic

/-! Two disjoint equal-residue pairs can exclude a nonconstant exponential
equation over an arbitrary extension of a prime field. -/

namespace W96CharacteristicQuartet

/-- Two affine labels of the same residue force the gap power to equal one. -/
theorem pow_gap_eq_one {K : Type*} [Field K] {G A B : K} {z d : ℕ}
    (hg : G ≠ 0) (hd : (d : K) = 0) (hz : G^z = A*(z : K) + B)
    (hx : G^(z+d) = A*((z+d : ℕ) : K) + B) : G^d = 1 := by
  apply mul_left_cancel₀ (pow_ne_zero z hg)
  calc
    G^z * G^d = G^(z+d) := (pow_add G z d).symm
    _ = A*((z+d : ℕ) : K) + B := hx
    _ = G^z * 1 := by rw [Nat.cast_add, hd, add_zero, hz, mul_one]

/-- When the gcd of the two gaps divides a power of the field characteristic,
the base is one. No bound on the degree of the extension field is required. -/
theorem eq_one_of_two_gap_powers {K : Type*} [Field K] (p h : ℕ) [ExpChar K p]
    {G : K} {d e : ℕ} (hd : G^d = 1) (he : G^e = 1) (hc : Nat.gcd d e ∣ p^h) :
    G = 1 := by
  have divisor : orderOf G ∣ p^h :=
    (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hd) (orderOf_dvd_of_pow_eq_one he)).trans hc
  have power : G^(p^h) = 1 := orderOf_dvd_iff_pow_eq_one.mp divisor
  have zero : (G-1)^(p^h) = 0 := by
    rw [sub_pow_expChar_pow, power, one_pow, sub_self]
  by_contra hG
  exact pow_ne_zero _ (sub_ne_zero.mpr hG) zero

end W96CharacteristicQuartet
