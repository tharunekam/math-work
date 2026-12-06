import Init

namespace Erdos132.CircleComparisonDet
open Lean.Grind
variable {R : Type} [CommRing R]

def wedge (x y u v : R) : R := x*v-y*u

def rowDet (a b c d e f : R) : R :=
  (c^2-a^2)*(e*f-a*b)-(c*d-a*b)*(e^2-a^2)

private theorem polynomial_identity (a b c d e f : R) :
    (a^2+b^2)*rowDet a b c d e f =
      wedge a b c d*wedge a b e f*wedge c d e f+
      a*e*wedge a b e f*((c^2+d^2)-(a^2+b^2))-
      a*c*wedge a b c d*((e^2+f^2)-(a^2+b^2)) := by
  unfold rowDet wedge
  grind

/-- For three vectors of equal Euclidean norm, the doubled-angle
comparison determinant has a Vandermonde-type product formula. -/
theorem equal_norm (a b c d e f : R) (second : c^2+d^2=a^2+b^2)
    (third : e^2+f^2=a^2+b^2) :
    (a^2+b^2)*rowDet a b c d e f =
      wedge a b c d*wedge a b e f*wedge c d e f := by
  have h := polynomial_identity a b c d e f
  rw [second,third] at h
  grind

/-- Three pairwise nonparallel displacements of one length yield two
independent comparison rows. This uses no square roots or divisions. -/
theorem independent (domain : ∀ x y : R, x*y=0 → x=0 ∨ y=0)
    (a b c d e f : R) (second : c^2+d^2=a^2+b^2) (third : e^2+f^2=a^2+b^2)
    (one : wedge a b c d≠0) (two : wedge a b e f≠0) (three : wedge c d e f≠0) :
    rowDet a b c d e f≠0 := by
  intro zero
  have h := equal_norm a b c d e f second third
  rw [zero] at h
  have product : (wedge a b c d*wedge a b e f)*wedge c d e f=0 := by grind
  have first := (domain _ _ product).resolve_right three
  exact ((domain _ _ first).resolve_left one |> two)

end Erdos132.CircleComparisonDet

#print axioms Erdos132.CircleComparisonDet.equal_norm
#print axioms Erdos132.CircleComparisonDet.independent
