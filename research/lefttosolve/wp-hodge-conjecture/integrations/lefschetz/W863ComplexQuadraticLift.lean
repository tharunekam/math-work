prelude
import W863QuadraticLift

/-! Exact coordinates for the real quadratic field adjoined with i.
Each element is (a+b√2) + (c+d√2)i, with rational a,b,c,d.
The graph of multiplication by √2 is scalar closed, fixed by ordinary
complex conjugation as a set, and projects onto the whole coordinate field.
Its rational points nevertheless consist of zero alone. -/

namespace W863ComplexQuadraticLift

open W863QuadraticLift

abbrev Scalar := Coordinates × Coordinates

def realNeg (x : Coordinates) : Coordinates := (-x.1, -x.2)
def realSub (x y : Coordinates) : Coordinates := add x (realNeg y)
def realEmbed (x : Coordinates) : Scalar := (x, (0, 0))
def rational (x : Rat) : Scalar := realEmbed (ofRat x)
def sqrtTwo : Scalar := realEmbed (0, 1)
def imaginaryUnit : Scalar := ((0, 0), (1, 0))

def complexAdd (z w : Scalar) : Scalar := (add z.1 w.1, add z.2 w.2)

def complexMul (z w : Scalar) : Scalar :=
  (realSub (mul z.1 w.1) (mul z.2 w.2), add (mul z.1 w.2) (mul z.2 w.1))

def conjugate (z : Scalar) : Scalar := (z.1, realNeg z.2)
def rootAction (z : Scalar) : Scalar := (timesRoot z.1, timesRoot z.2)

private theorem realNeg_neg (z : Coordinates) : realNeg (realNeg z) = z := by
  apply Prod.ext <;> simp only [realNeg, Rat.neg_neg]

private theorem realNeg_add (z w : Coordinates) :
    realNeg (add z w) = add (realNeg z) (realNeg w) := by
  apply Prod.ext <;> simp only [realNeg, add, Rat.neg_add]

private theorem mul_neg_right (z w : Coordinates) : mul z (realNeg w) = realNeg (mul z w) := by
  apply Prod.ext <;> simp only [mul, realNeg, Rat.mul_neg, Rat.neg_add]

private theorem mul_neg_left (z w : Coordinates) : mul (realNeg z) w = realNeg (mul z w) := by
  apply Prod.ext <;> simp only [mul, realNeg, Rat.neg_mul, Rat.mul_neg, Rat.neg_add]

private theorem timesRoot_neg (z : Coordinates) :
    timesRoot (realNeg z) = realNeg (timesRoot z) := by
  apply Prod.ext <;> simp only [timesRoot, realNeg, Rat.mul_neg]

theorem sqrtTwo_square : complexMul sqrtTwo sqrtTwo = rational 2 := by
  simp [complexMul, sqrtTwo, rational, realEmbed, ofRat, realSub, realNeg, mul, add,
    Rat.zero_add, Rat.add_zero]
theorem imaginaryUnit_square : complexMul imaginaryUnit imaginaryUnit = rational (-1) := by
  simp [complexMul, imaginaryUnit, rational, realEmbed, ofRat, realSub, realNeg, mul, add,
    Rat.zero_add, Rat.add_zero]

theorem conjugate_real (x : Coordinates) : conjugate (realEmbed x) = realEmbed x := rfl
theorem conjugate_i : conjugate imaginaryUnit = ((0, 0), (-1, 0)) := by decide
theorem conjugate_involutive (z : Scalar) : conjugate (conjugate z) = z := by
  apply Prod.ext
  · rfl
  · exact realNeg_neg _

theorem conjugate_add (z w : Scalar) :
    conjugate (complexAdd z w) = complexAdd (conjugate z) (conjugate w) := by
  apply Prod.ext
  · rfl
  · exact realNeg_add _ _

theorem conjugate_mul (z w : Scalar) :
    conjugate (complexMul z w) = complexMul (conjugate z) (conjugate w) := by
  apply Prod.ext <;> simp only [conjugate, complexMul, mul_neg_left, mul_neg_right,
    realNeg_neg, realNeg_add]

/-- The operator is multiplication by the actual scalar with coordinates √2. -/
theorem mul_sqrtTwo (z : Scalar) : complexMul sqrtTwo z = rootAction z := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp [complexMul, sqrtTwo, realEmbed, realSub, realNeg, mul, add, rootAction,
      timesRoot, Rat.zero_add, Rat.add_zero]

theorem rootAction_add (z w : Scalar) :
    rootAction (complexAdd z w) = complexAdd (rootAction z) (rootAction w) := by
  apply Prod.ext <;> exact timesRoot_add _ _

theorem rootAction_mul (a z : Scalar) :
    rootAction (complexMul a z) = complexMul a (rootAction z) := by
  apply Prod.ext <;> simp only [rootAction, complexMul, realSub, timesRoot_add,
    timesRoot_neg, timesRoot_mul]

theorem rootAction_conjugate (z : Scalar) :
    rootAction (conjugate z) = conjugate (rootAction z) := by
  apply Prod.ext
  · rfl
  · exact timesRoot_neg _

def graph (p : Scalar × Scalar) : Prop := p.2 = rootAction p.1

theorem graph_zero : graph (rational 0, rational 0) := by
  simp [graph, rational, realEmbed, ofRat, rootAction, timesRoot]

theorem graph_add {p q : Scalar × Scalar} (hp : graph p) (hq : graph q) :
    graph (complexAdd p.1 q.1, complexAdd p.2 q.2) := by
  change complexAdd p.2 q.2 = rootAction (complexAdd p.1 q.1)
  rw [rootAction_add, show p.2 = rootAction p.1 from hp, show q.2 = rootAction q.1 from hq]

theorem graph_smul {p : Scalar × Scalar} (hp : graph p) (a : Scalar) :
    graph (complexMul a p.1, complexMul a p.2) := by
  change complexMul a p.2 = rootAction (complexMul a p.1)
  rw [rootAction_mul, show p.2 = rootAction p.1 from hp]

theorem graph_conjugate_iff (p : Scalar × Scalar) :
    graph (conjugate p.1, conjugate p.2) ↔ graph p := by
  change conjugate p.2 = rootAction (conjugate p.1) ↔ p.2 = rootAction p.1
  rw [rootAction_conjugate]
  constructor
  · intro h
    simpa only [conjugate_involutive] using congrArg conjugate h
  · exact congrArg conjugate

theorem strict_projection (z : Scalar) : ∃ p : Scalar × Scalar, graph p ∧ p.1 = z :=
  ⟨(z, rootAction z), rfl, rfl⟩

theorem rational_graph_points (x y : Rat) :
    graph (rational x, rational y) ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    apply (W863QuadraticLift.rational_points x y).mp
    exact congrArg Prod.fst (show rational y = rootAction (rational x) from h)
  · rintro ⟨rfl, rfl⟩
    exact graph_zero

theorem one_has_no_rational_lift :
    ¬ ∃ p : Rat × Rat, p.1 = 1 ∧ graph (rational p.1, rational p.2) := by
  rintro ⟨p, hp, h⟩
  have hz := ((rational_graph_points p.1 p.2).mp h).1
  exact (by decide : (1 : Rat) ≠ 0) (hp.symm.trans hz)

/-- Flipping √2 while keeping i fixed is a different operation. Its image of
the graph point (1,√2) lies outside the graph. -/
def rootFlip (z : Scalar) : Scalar := ((z.1.1, -z.1.2), (z.2.1, -z.2.2))

theorem conjugations_differ :
    conjugate sqrtTwo = sqrtTwo ∧ rootFlip sqrtTwo ≠ sqrtTwo ∧
    graph (rational 1, sqrtTwo) ∧ ¬ graph (rootFlip (rational 1), rootFlip sqrtTwo) := by
  simp [graph, conjugate, rootFlip, sqrtTwo, rational, realEmbed, ofRat, realNeg, rootAction, timesRoot]
  decide

end W863ComplexQuadraticLift
