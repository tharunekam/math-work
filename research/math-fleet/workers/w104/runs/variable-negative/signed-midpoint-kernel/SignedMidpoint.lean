import Init

namespace MathFleet.W104.SignedMidpoint

theorem difference_product (q a : Nat) (hs : a*a = q+q) :
    (q+1-a)*(q+1+a) = q*q+1 := by
  have h : (q+1)*(q+1) = q*q+q+q+1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  rw [Nat.sub_mul, Nat.mul_add, Nat.mul_add a, Nat.mul_comm a (q+1), h, hs]
  omega

theorem binary_difference_product (k : Nat) :
    let q := 2^(2*k+1)
    let a := 2^(k+1)
    (q+1-a)*(q+1+a) = q*q+1 := by
  apply difference_product
  rw [← Nat.pow_add, show (k+1)+(k+1)=(2*k+1)+1 by omega, Nat.pow_succ]
  omega

theorem exponent_congruence (k : Nat) :
    let q := 2^(2*k+1)
    let a := 2^(k+1)
    (q+1-a)*(q+1+a) % (q*q-1) = 2 := by
  let q := 2^(2*k+1)
  let a := 2^(k+1)
  change (q+1-a)*(q+1+a) % (q*q-1) = 2
  have hq : 2 ≤ q := by
    have hp := Nat.two_pow_pos (2*k)
    dsimp [q]
    rw [Nat.pow_succ]
    omega
  have hqq : 4 ≤ q*q := Nat.mul_le_mul hq hq
  rw [show (q+1-a)*(q+1+a)=q*q+1 from binary_difference_product k,
      show q*q+1=(q*q-1)+2 by omega, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (by omega)

#print axioms difference_product
#print axioms binary_difference_product
#print axioms exponent_congruence
end MathFleet.W104.SignedMidpoint
