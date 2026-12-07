import Mathlib

namespace Erdos132.ThreeStepDiameter

abbrev Point := ℝ × ℝ

def dot (x y : Point) : ℝ := x.1*y.1+x.2*y.2
def sq (x y : Point) : ℝ := (x.1-y.1)^2+(x.2-y.2)^2

/-- A unit-circle boundary arc has a strict middle when seen from a nonzero
second center. These are the two coordinates of the scalar-product argument. -/
theorem middle {a b c e : Point} {r s : ℝ}
    (ra : 0<r) (sc : 0<s) (chord : 1<r+s)
    (abscissa : b.1=r*a.1+s*c.1) (ordinate : b.2=r*a.2+s*c.2)
    (unitA : dot a a=1) (unitB : dot b b=1) (unitC : dot c c=1)
    (nonzero : 0<dot e e) (left : sq e a≤1) (right : sq e c≤1) :
    sq e b<1 := by
  have first : dot e e ≤ 2*dot e a := by
    unfold sq dot at left unitA ⊢
    nlinarith
  have last : dot e e ≤ 2*dot e c := by
    unfold sq dot at right unitC ⊢
    nlinarith
  have dotEq : dot e b = r*dot e a+s*dot e c := by
    unfold dot
    rw [abscissa,ordinate]
    ring
  have lower := mul_lt_mul_of_pos_right chord nonzero
  have sum := add_le_add (mul_le_mul_of_nonneg_left first ra.le) (mul_le_mul_of_nonneg_left last sc.le)
  have strict : dot e e < 2*dot e b := by rw [dotEq]; nlinarith
  unfold sq dot at strict unitB ⊢
  nlinarith

/-- Removing a leaf or an isolated vertex preserves strictly positive edge excess. -/
theorem peel (vertices edges degree : ℕ) (excess : vertices < edges)
    (present : 0<vertices) (leaf : degree≤1) : vertices-1 < edges-degree := by omega

#print axioms middle
#print axioms peel

end Erdos132.ThreeStepDiameter
