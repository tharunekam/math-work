import Mathlib

namespace Fleet661

theorem sixth_root_radial_factorization {R : Type*} [CommRing R] (a b : R) :
    (a+b)*(a^2+a*b+b^2)*(a^2-a*b+b^2) =
      a^5+a^4*b+a^3*b^2+a^2*b^3+a*b^4+b^5 := by
  ring

theorem sixth_root_primitive_factor {F : Type*} [Field F] {r a b : F}
    (h : r^3 = -1) (hne : r ≠ -1) (hr : a = r*b) :
    a^2-a*b+b^2 = 0 := by
  have hp : (r+1)*(r^2-r+1) = 0 := by
    linear_combination h
  have hnr : r+1 ≠ 0 := by
    intro hz
    apply hne
    linear_combination hz
  have hs : r^2-r+1 = 0 := (mul_eq_zero.mp hp).resolve_left hnr
  rw [hr]
  linear_combination b^2 * hs

def sixthAxisA : Finset (ℤ × ℤ) :=
  {(382,0),(382,382),(0,382),(-382,0),(-382,-382),(0,-382)}
def sixthDiagonalB : Finset (ℤ × ℤ) :=
  {(590,295),(295,590),(-295,295),(-590,-295),(-295,-590),(295,-295)}
def sixthOrbitSq (p : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ :=
  (p.1.1-p.2.1)^2 - (p.1.1-p.2.1)*(p.1.2-p.2.2) + (p.1.2-p.2.2)^2

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem sixthOrbit_certificate :
    sixthAxisA.card = 6 ∧ sixthDiagonalB.card = 6 ∧
    Disjoint sixthAxisA sixthDiagonalB ∧
    (sixthAxisA.product sixthDiagonalB).image sixthOrbitSq =
      ({68929,406999,745069} : Finset ℤ) := by
  decide

theorem sixthOrbit_divisors :
    7 ∣ (68929 : ℕ) ∧ 43 ∣ (68929 : ℕ) ∧
    19 ∣ (406999 : ℕ) ∧ 31 ∣ (406999 : ℕ) ∧
    13 ∣ (745069 : ℕ) ∧ 37 ∣ (745069 : ℕ) ∧
    Nat.gcd (Nat.gcd 68929 406999) 745069 = 1 := by
  decide

end Fleet661
