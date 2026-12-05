import Init.Omega
import Init.Data.Nat.Lemmas

namespace Erickson.Cutoffs

theorem quotient_cut {g p P z : Nat} (bound : 48*p^2 ≤ P) (hz : 0 < z)
    (split : g=P*z) : 4*p^2*(5*(2*z)+1) ≤ g := by
  have h1 := Nat.mul_le_mul_right z bound
  have h2 := Nat.mul_le_mul_left (p^2) (show 1 ≤ z by omega)
  have lhs : 4*p^2*(5*(2*z)+1) = 40*(p^2*z) + 4*p^2 := by
    rw [Nat.mul_add, Nat.mul_one]
    congr 1
    calc
      4 * p^2 * (5 * (2*z)) = (4*5*2)*(p^2*z) := by ac_rfl
      _ = _ := by rfl
  have rhs : 48 * p^2 * z = 48 * (p^2 * z) := Nat.mul_assoc _ _ _
  rw [Nat.mul_one] at h2
  omega

theorem four_product {p n a b c d : Nat} (small : 31 ≤ n) (above : p ≤ 32*n)
    (ha : n ≤ a) (hb : 2*n ≤ b) (hc : 4*n ≤ c) (hd : 8*n ≤ d) :
    48*p^2 ≤ a*b*c*d := by
  have square : 768 ≤ n*n := by
    have h := Nat.mul_le_mul small small
    omega
  have hfour := Nat.mul_le_mul_right (n*n) square
  have hps := Nat.pow_le_pow_left above 2
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) hd
  calc
    48*p^2 ≤ 48*(32*n)^2 := Nat.mul_le_mul_left _ hps
    _ = 64*(768*(n*n)) := by
      rw [Nat.pow_two]
      calc
        _ = (48*32*32)*(n*n) := by ac_rfl
        _ = (64*768)*(n*n) := by rfl
        _ = _ := Nat.mul_assoc _ _ _
    _ ≤ 64*((n*n)*(n*n)) := Nat.mul_le_mul_left _ hfour
    _ = n*(2*n)*(4*n)*(8*n) := by
      calc
        _ = (2*4*8)*((n*n)*(n*n)) := by rfl
        _ = _ := by ac_rfl
    _ ≤ a*b*c*d := hprod

#print axioms four_product
#print axioms quotient_cut
end Erickson.Cutoffs
