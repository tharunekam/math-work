import Mathlib.Tactic.Ring

namespace Erdos132.FiveSpokeCentroid

variable {R : Type*} [CommRing R]

/-- The sum of squared split-coordinate distances to the origin and four pins. -/
def spokeSum (x y a b c d A B C D : R) : R :=
  x*y + (x-a)*(y-A) + (x-b)*(y-B) + (x-c)*(y-C) + (x-d)*(y-D)

/-- The product of the coordinates of five times the displacement from the
centroid is an affine function of the sum of the five squared spokes. -/
theorem centroid_identity (x y a b c d A B C D : R) :
    (5*x-(a+b+c+d))*(5*y-(A+B+C+D)) =
      5*spokeSum x y a b c d A B C D +
        (a+b+c+d)*(A+B+C+D) - 5*(a*A+b*B+c*C+d*D) := by
  unfold spokeSum
  ring

/-- Equal sums of marked spokes place both potential markers on the same
centroidal circle, after identifying the two coordinates as complex conjugates. -/
theorem same_centroid_radius (x y u v a b c d A B C D : R)
    (h : spokeSum x y a b c d A B C D = spokeSum u v a b c d A B C D) :
    (5*x-(a+b+c+d))*(5*y-(A+B+C+D)) =
      (5*u-(a+b+c+d))*(5*v-(A+B+C+D)) := by
  rw [centroid_identity, centroid_identity, h]

#print axioms centroid_identity
#print axioms same_centroid_radius

end Erdos132.FiveSpokeCentroid
