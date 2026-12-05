module
prelude
public import Init

@[expose] public section
namespace Erdos41.SalemShellSeparation

/-- After the first different base-4096 children, the two arbitrary tails
may reduce or increase the digit difference by at most one child unit. -/
theorem first_split {u v tails tailt : Int} (gap : 8≤v-u) (span : v-u≤4088)
    (h : Int) (hpos : 0≤h) (ls : 0≤tails) (us : tails≤h)
    (lt : 0≤tailt) (ut : tailt≤h) :
    7*h ≤ (v-u)*h+tailt-tails ∧ (v-u)*h+tailt-tails ≤ 4089*h := by
  have a := Int.mul_le_mul_of_nonneg_right gap hpos
  have b := Int.mul_le_mul_of_nonneg_right span hpos
  omega

/-- Either side of a signed difference gap remains a whole low scale
away from the shell [2h,3h]. -/
theorem gap_excludes_shell {d x h : Int} (hp : 0≤h) (hx : 2*h≤x) (hy : x≤3*h)
    (bands : d≤h ∨ 7*h≤d) : d+h≤x ∨ x+h≤d := by
  omega

/-- One sufficiently larger shell dominates both smaller signs. -/
theorem one_large {h k x y z : Int} (small : 0≤h) (large : 4096*h≤k)
    (sites : 2*k≤x ∧ y≤3*h ∧ z≤3*h) : k≤x-y-z := by
  omega

/-- Two sites of sheet [2h,3h] on the same side dominate a third. -/
theorem two_large {h x y z : Int} (sites : 2*h≤x ∧ 2*h≤y ∧ z≤3*h) :
    h≤x+y-z := by omega

/-- Numeric Fourier exponents in the shellwise inversion argument:
gamma=17/48 lies strictly above one-third and below half of 3/4. -/
theorem exponents : 48<3*17 ∧ 2*17<48 ∧ 4*(2*17)<3*48 := by decide

end Erdos41.SalemShellSeparation

#print axioms Erdos41.SalemShellSeparation.first_split
#print axioms Erdos41.SalemShellSeparation.gap_excludes_shell
#print axioms Erdos41.SalemShellSeparation.one_large
#print axioms Erdos41.SalemShellSeparation.two_large
