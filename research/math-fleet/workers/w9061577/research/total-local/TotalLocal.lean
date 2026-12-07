import Mathlib

namespace W9061577.TotalLocal

/-- This form of the dyadic expansion is denominator-free; u=3x−T,
v=3y−T, and 3z−T=−u−v. -/
theorem centered (x y z N T u v : ℤ) (hT : T = x+y+z)
    (hu : u = 3*x-T) (hv : v = 3*y-T)
    (h : x^3+y^3+z^3 = T+N) :
    9*N+9*T-T^3 = 2*T*(u^2+u*v+v^2)-u*v*(u+v) := by
  subst T u v
  linear_combination -9*h

theorem scaled (T a b d : ℤ) :
    2*T*((2*d*a)^2+(2*d*a)*(2*d*b)+(2*d*b)^2) -
      (2*d*a)*(2*d*b)*(2*d*a+2*d*b) =
      8*d^2*(T*(a^2+a*b+b^2)-d*a*b*(a+b)) := by ring

theorem primitive_parity : ∀ (T a b d : ZMod 2), T=1 → a≠0 ∨ b≠0 →
    T*(a^2+a*b+b^2)-d*a*b*(a+b)=1 := by decide

private def allowed3 (t : ZMod 27) : Bool :=
  ([0,1,2,3,4,5,6,10,11,12,13,14,19,20,21,22,23] : List (ZMod 27)).contains t

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem three_test : ∀ (x y z : ZMod 27),
    x^3+y^3+z^3 = x+y+z+210768 → allowed3 (x+y+z) = true := by decide

theorem five_test : ∀ (x y z : ZMod 5),
    x^3+y^3+z^3 = x+y+z+210768 → x+y+z=0 ∨ x+y+z=1 ∨ x+y+z=2 := by decide

theorem seven_test : ∀ (x y z : ZMod 7),
    x^3+y^3+z^3 = x+y+z+210768 → x+y+z≠0 := by decide

theorem odd_obstructions (x y z T : ℤ) (ht : T=x+y+z)
    (h : x^3+y^3+z^3=T+210768) :
    allowed3 (T : ZMod 27) = true ∧
      ((T : ZMod 5)=0 ∨ (T : ZMod 5)=1 ∨ (T : ZMod 5)=2) ∧ (T : ZMod 7)≠0 := by
  subst T
  constructor
  · push_cast
    apply three_test
    simpa only [Int.cast_add, Int.cast_pow, Int.cast_ofNat] using
      congrArg (fun v : ℤ => (v : ZMod 27)) h
  constructor
  · push_cast
    apply five_test
    simpa only [Int.cast_add, Int.cast_pow, Int.cast_ofNat] using
      congrArg (fun v : ℤ => (v : ZMod 5)) h
  · push_cast
    apply seven_test
    simpa only [Int.cast_add, Int.cast_pow, Int.cast_ofNat] using
      congrArg (fun v : ℤ => (v : ZMod 7)) h

end W9061577.TotalLocal
