import Mathlib

/- Arithmetic bridge only. Not a checked receipt or a root proof. -/
namespace W13OddPrimeGap

theorem base_power_inequality (q : ℕ) (hq : 5 ≤ q) :
    48 * (2 + 2)^2 ≤ q^2 * (q^2 + 6) := by
  have hq2 : 25 ≤ q^2 := by nlinarith
  calc
    48 * (2 + 2)^2 ≤ 25 * (25 + 6) := by norm_num
    _ ≤ q^2 * (q^2 + 6) := Nat.mul_le_mul hq2 (by omega)

theorem square_budget (q u h t : ℕ)
    (hs : 16 * (h+2)^2 ≤ q^2*u)
    (ht : t^2 ≤ 4*u) :
    (2*(h+2)*t)^2 ≤ (q*u)^2 := by
  calc
    (2*(h+2)*t)^2 = 4*(h+2)^2*t^2 := by ring
    _ ≤ 4*(h+2)^2*(4*u) := Nat.mul_le_mul_left _ ht
    _ = (16*(h+2)^2)*u := by ring
    _ ≤ (q^2*u)*u := Nat.mul_le_mul_right _ hs
    _ = (q*u)^2 := by ring

theorem predecessor_failure (r k t : ℕ) (hr : 1 ≤ r) (ht : k+3 < t) :
    r+k+2 < (r-1)+t := by omega

#print axioms base_power_inequality
#print axioms square_budget
#print axioms predecessor_failure

end W13OddPrimeGap
