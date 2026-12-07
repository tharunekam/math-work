import Init
namespace Erdos132.LacunaryConicSupport

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The six monomials 1,X,Y,X²,XY,Y². -/
def exponent (i : Fin 6) : Int × Int :=
  match i.val with
  | 0 => (0,0) | 1 => (1,0) | 2 => (0,1)
  | 3 => (2,0) | 4 => (1,1) | _ => (0,2)

def determinant (a b c d : Fin 6) : Int :=
  let a := exponent a
  let b := exponent b
  let c := exponent c
  let d := exponent d
  (a.1-b.1)*(c.2-d.2)-(a.2-b.2)*(c.1-d.1)

/-- Restricting the quadratic support to any exponent line normal to the
difference of two monomials gives Laurent degree span at most four. -/
theorem cross_span : ∀ a b c d : Fin 6,
    -4≤determinant a b c d ∧ determinant a b c d≤4 := by decide

end Erdos132.LacunaryConicSupport
#print axioms Erdos132.LacunaryConicSupport.cross_span
