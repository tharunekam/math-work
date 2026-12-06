import Mathlib

namespace Fleet661

theorem third_root_radial_factor {F : Type*} [Field F] {r a b : F}
    (h : r^3 = 1) (hne : r ≠ 1) (hr : a = r*b) :
    a^2 + a*b + b^2 = 0 := by
  have hp : (r-1)*(r^2+r+1) = 0 := by
    linear_combination h
  have hs : r^2+r+1 = 0 := (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hne)
  rw [hr]
  linear_combination b^2 * hs

def eisensteinThreeA : Finset (ℤ × ℤ) := {(50,0),(0,50),(-50,-50)}
def eisensteinThreeB : Finset (ℤ × ℤ) := {(-83,0),(0,-83),(83,83)}

def eisensteinThreeSq (p : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ :=
  (p.1.1-p.2.1)^2 - (p.1.1-p.2.1)*(p.1.2-p.2.2) + (p.1.2-p.2.2)^2

theorem eisensteinThree_certificate :
    eisensteinThreeA.card = 3 ∧ eisensteinThreeB.card = 3 ∧
    Disjoint eisensteinThreeA eisensteinThreeB ∧
    (eisensteinThreeA.product eisensteinThreeB).image eisensteinThreeSq =
      ({5239,17689} : Finset ℤ) := by
  decide

theorem eisensteinThree_divisors :
    13 ∣ (5239 : ℕ) ∧ 31 ∣ (5239 : ℕ) ∧
    7 ∣ (17689 : ℕ) ∧ 19 ∣ (17689 : ℕ) ∧ Nat.gcd 5239 17689 = 1 := by
  decide

end Fleet661
