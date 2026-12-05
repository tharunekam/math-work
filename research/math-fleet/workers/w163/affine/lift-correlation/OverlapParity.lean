prelude
import Init.Data.Bool

namespace W163.LiftCorrelation

def quad (a b c d : Bool) : Bool := a ^^ (b ^^ (c ^^ d))

def lbl (p q c : Bool) : Bool := p ^^ (q ^^ c)

/-- Switching labels by a potential preserves parity around a common four-cycle. -/
theorem quad_coboundary (p q r s a b c d : Bool) :
    quad (lbl p q a) (lbl q r b) (lbl r s c) (lbl s p d) = quad a b c d := by
  unfold quad lbl
  decide +revert

/-- Two different cycle parities cannot be realized by one common graph. -/
theorem conflicting_four_cycle
    (g03 g34 g46 g60 p0 p3 p4 p6 q0 q3 q4 q6 : Bool)
    (hp03 : g03 = lbl p0 p3 true)
    (hp34 : g34 = lbl p3 p4 false)
    (hp46 : g46 = lbl p4 p6 false)
    (hp60 : g60 = lbl p6 p0 false)
    (hq03 : g03 = lbl q0 q3 false)
    (hq34 : g34 = lbl q3 q4 false)
    (hq46 : g46 = lbl q4 q6 false)
    (hq60 : g60 = lbl q6 q0 false) : False := by
  have hp : quad g03 g34 g46 g60 = true := by
    rw [hp03, hp34, hp46, hp60, quad_coboundary] <;> decide
  have hq : quad g03 g34 g46 g60 = false := by
    rw [hq03, hq34, hq46, hq60, quad_coboundary] <;> decide
  rw [hp] at hq
  cases hq

/-- Pairwise cycle overlaps can be forests without joint independence:
the three theta-cycle parities are determined by three path parities. -/
theorem theta_relation (a b c : Bool) :
    ((a ^^ b) ^^ ((b ^^ c) ^^ (a ^^ c))) = false := by
  decide +revert

#print axioms quad_coboundary
#print axioms conflicting_four_cycle
#print axioms theta_relation

end W163.LiftCorrelation
