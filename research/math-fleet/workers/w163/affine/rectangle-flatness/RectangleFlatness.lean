prelude
import Init.Data.Bool
import Init.Data.BitVec

namespace W163.RectangleFlatness

def quad (a b c d : Bool) : Bool := a ^^ (b ^^ (c ^^ d))
def switch (a p q : Bool) : Bool := a ^^ (p ^^ q)

/-- Rectangle defect is invariant under switching. -/
theorem switch_quad (a b c d p q r s : Bool) :
    quad (switch a p q) (switch b q r) (switch c r s) (switch d s p)
      = quad a b c d := by
  unfold quad switch
  decide +revert

/-- With the two basis edges normalized to zero, a flat rectangle
forces translation invariance on the other pair. -/
theorem normalized_rect (a b : Bool) (h : quad false a false b = false) :
    a = b := by
  cases a <;> cases b <;> simp_all [quad]

/-- Adjacent commuting basis steps have equal path parity. -/
theorem commute_steps (a b c d : Bool) (h : quad a b c d = false) :
    (a ^^ b) = (c ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [quad]

/-- Explicit witness that globally flat directions need not be span-closed. -/
def edge (x y : BitVec 3) : Bool :=
  (x ^^^ y == 3) && (x.toNat >= 4) && (y.toNat >= 4)

def rect (x u v : BitVec 3) : Bool :=
  quad (edge x (x ^^^ u)) (edge (x ^^^ u) (x ^^^ u ^^^ v))
    (edge (x ^^^ u ^^^ v) (x ^^^ v)) (edge (x ^^^ v) x)

theorem nonclosure_witness : rect 0 3 4 = true := by decide

#print axioms switch_quad
#print axioms normalized_rect
#print axioms commute_steps
#print axioms nonclosure_witness

end W163.RectangleFlatness
