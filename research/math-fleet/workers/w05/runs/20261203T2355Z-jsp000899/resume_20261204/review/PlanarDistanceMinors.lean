import Mathlib.Tactic.Ring

/-! Algebra of rectangular arrays of cross distances in a plane. -/
namespace PlanarDistanceMinors
variable {R : Type*} [CommRing R]

def sq (a b : R × R) : R := (a.1-b.1)^2 + (a.2-b.2)^2
def dot (a b : R × R) : R := a.1*b.1 + a.2*b.2
def area (a b : R × R) : R := a.1*b.2-a.2*b.1

/-- Mixed finite differences of squared distances are negative twice the
dot products of successive edge vectors. -/
theorem distanceDifference (a a' b b' : R × R) :
    sq a' b' - sq a' b - sq a b' + sq a b =
    -2 * dot (a'-a) (b'-b) := by
  simp only [sq, dot, Prod.fst_sub, Prod.snd_sub]
  ring

theorem twoEdgeMinor (a b u v : R × R) :
    dot a u * dot b v - dot a v * dot b u = area a b * area u v := by
  unfold dot area
  ring

/-- Each 3-by-3 matrix of planar cross dot products is singular. -/
theorem threeEdgeMinor (a b c u v w : R × R) :
    dot a u * (dot b v * dot c w - dot b w * dot c v)
    - dot a v * (dot b u * dot c w - dot b w * dot c u)
    + dot a w * (dot b u * dot c v - dot b v * dot c u) = 0 := by
  unfold dot
  ring

#print axioms distanceDifference
#print axioms twoEdgeMinor
#print axioms threeEdgeMinor
end PlanarDistanceMinors
