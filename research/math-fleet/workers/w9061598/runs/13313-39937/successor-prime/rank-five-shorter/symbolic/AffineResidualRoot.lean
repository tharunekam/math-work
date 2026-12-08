import Mathlib

namespace E1052.AffineResidualRoot

/-- In the residue ring of a symbolic prime q = j*r-1, a simultaneous factor of s+1
annihilates j^a * C + 1 when the cofactor is C = r^a*s. -/
theorem affine_annihilator {R : Type*} [CommRing R] (j r s : R) (a : ℕ)
    (hjr : j*r = 1) (hs : s = -1) : j^a * (r^a*s) + 1 = 0 := by
  calc
    j^a * (r^a*s) + 1 = (j*r)^a * s + 1 := by rw [mul_pow, mul_assoc]
    _ = 0 := by simp [hjr, hs]

private theorem power_gap (r k : ℕ) (hr : 0 < r) :
    (r-1)^(k+1) + r^k ≤ r^(k+1) := by
  calc
    (r-1)^(k+1) + r^k = (r-1)^k*(r-1) + r^k := by rw [Nat.pow_succ]
    _ ≤ r^k*(r-1) + r^k := Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le r 1) k)) _
    _ = r^(k+1) := by
      rw [← Nat.mul_succ, Nat.sub_add_cancel (by omega : 1 ≤ r), Nat.pow_succ]

/-- Isolate r when C = r^a (2 H (j r - 1) r^b - 1). The entire lower
order contribution is at most one leading-coefficient times r^(e-1). -/
theorem affine_root_bracket (r a b H j : ℕ) (hr : 1 < r) (hH : 0 < H) (hj : 2 ≤ j) :
    let A := 2*H*j
    let e := a+b+1
    let c := A*r^e - (2*H*r^(a+b) + r^a)
    A*(r-1)^e ≤ c ∧ c < A*r^e := by
  dsimp only
  have coeff : 2*H+1 ≤ 2*H*j := calc
    2*H+1 ≤ (2*H)*2 := by omega
    _ ≤ 2*H*j := Nat.mul_le_mul_left _ hj
  have ra : r^a ≤ r^(a+b) := Nat.pow_le_pow_right (by omega) (by omega)
  have subBound : 2*H*r^(a+b) + r^a ≤ (2*H*j)*r^(a+b) := calc
    _ ≤ 2*H*r^(a+b) + r^(a+b) := Nat.add_le_add_left ra _
    _ = (2*H+1)*r^(a+b) := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ (2*H*j)*r^(a+b) := Nat.mul_le_mul_right _ coeff
  have gap := Nat.mul_le_mul_left (2*H*j) (power_gap r (a+b) (by omega))
  rw [Nat.mul_add] at gap
  have positive : 0 < (2*H*j)*r^(a+b+1) := by positivity
  have smallPositive : 0 < r^a := Nat.pow_pos (by omega)
  omega

/-- A half-open exact root enclosure admits only the successor of the computed index. -/
theorem bracket_identifies_index (A e c g r : ℕ)
    (hr : 0 < r) (lo : A*(r-1)^e ≤ c) (hi : c < A*r^e)
    (gl : A*g^e ≤ c) (gu : c < A*(g+1)^e) : r = g+1 := by
  have upper : g < r := by
    by_contra! bad
    have p := Nat.mul_le_mul_left A (Nat.pow_le_pow_left bad e)
    omega
  have lower : r-1 ≤ g := by
    by_contra! bad
    have h : g+1 ≤ r-1 := by omega
    have p := Nat.mul_le_mul_left A (Nat.pow_le_pow_left h e)
    omega
  omega

end E1052.AffineResidualRoot
