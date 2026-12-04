import Mathlib.Tactic.Ring

/-!
# The omitted collinearity in the eleven-label cubic construction

The fixed homogeneous frame at labels −5, −4, −3, −1 consists of the three
coordinate vectors and (1,1,1). The fifth seed, at label 0, is (u,v,1).
The other six vectors are cross products of the two joins listed for each
new label in `cubic-local-rigidity.md` and `check-cubic-projective-circuit.py`.

All coordinates below are raw polynomial representatives. Every identity
holds over an arbitrary commutative ring, including at special parameters
where a constructed vector vanishes. Interpreting them as unique projective
points requires nonzero representatives and the corresponding nondegeneracy.
-/

namespace CubicProjectiveClosure

abbrev HCoord (R : Type*) := R × R × R

variable {R : Type*} [CommRing R]

/-- Homogeneous cross product for both joins and meets. -/
def cross (p q : HCoord R) : HCoord R :=
  (p.2.1 * q.2.2 - p.2.2 * q.2.1,
   p.2.2 * q.1 - p.1 * q.2.2,
   p.1 * q.2.1 - p.2.1 * q.1)

/-- Determinant of the three rows p,q,r. -/
def det (p q r : HCoord R) : R :=
  (cross p q).1 * r.1 + (cross p q).2.1 * r.2.1 + (cross p q).2.2 * r.2.2

/-- Raw meet of the joins pq and rs. -/
def intersectJoins (p q r s : HCoord R) : HCoord R :=
  cross (cross p q) (cross r s)

/-- Each construction step satisfies both of its defining incidence rows. -/
theorem intersectJoins_incident (p q r s : HCoord R) :
    det p q (intersectJoins p q r s) = 0 ∧ det r s (intersectJoins p q r s) = 0 := by
  constructor
  all_goals
    dsimp only [det, intersectJoins, cross]
    ring

def negFive : HCoord R := (1, 0, 0)
def negFour : HCoord R := (0, 1, 0)
def negThree : HCoord R := (0, 0, 1)
def negOne : HCoord R := (1, 1, 1)
def zeroSeed (u v : R) : HCoord R := (u, v, 1)

def pointFour (u v : R) : HCoord R :=
  intersectJoins negFour (zeroSeed u v) negThree negOne

def pointOne (u v : R) : HCoord R :=
  intersectJoins negFive (pointFour u v) negOne (zeroSeed u v)

def pointThree (u v : R) : HCoord R :=
  intersectJoins negFour (pointOne u v) negThree (zeroSeed u v)

def pointTwo (u v : R) : HCoord R :=
  intersectJoins negFive (pointThree u v) negThree (pointOne u v)

def pointNegTwo (u v : R) : HCoord R :=
  intersectJoins negOne (pointThree u v) (zeroSeed u v) (pointTwo u v)

def pointFive (u v : R) : HCoord R :=
  intersectJoins negFive (zeroSeed u v) negFour negOne

/-- The construction of label 5 gives (1,v,1) before any normalization. -/
theorem pointFive_eq (u v : R) : pointFive u v = (1, v, 1) := by
  apply Prod.ext
  · dsimp only [pointFive, intersectJoins, cross, negFive, zeroSeed, negFour, negOne]
    ring
  · apply Prod.ext
    all_goals
      dsimp only [pointFive, intersectJoins, cross, negFive, zeroSeed, negFour, negOne]
      ring

set_option maxHeartbeats 2000000 in
/-- The raw homogeneous coordinates of label −2 satisfy y=v x identically. -/
theorem pointNegTwo_on_line (u v : R) :
    (pointNegTwo u v).2.1 = v * (pointNegTwo u v).1 := by
  dsimp only [pointNegTwo, pointTwo, pointThree, pointOne, pointFour,
    intersectJoins, cross, negFive, negFour, negThree, negOne, zeroSeed]
  ring

/-- The thirteenth collinearity determinant, for labels (−3,−2,5), vanishes. -/
theorem omitted_determinant (u v : R) :
    det negThree (pointNegTwo u v) (pointFive u v) = 0 := by
  calc
    det negThree (pointNegTwo u v) (pointFive u v) =
        -(pointNegTwo u v).2.1 + (pointNegTwo u v).1 * v := by
      rw [pointFive_eq]
      dsimp only [det, cross, negThree]
      ring
    _ = 0 := by
      rw [pointNegTwo_on_line]
      ring

end CubicProjectiveClosure

#print axioms CubicProjectiveClosure.intersectJoins_incident
#print axioms CubicProjectiveClosure.pointFive_eq
#print axioms CubicProjectiveClosure.pointNegTwo_on_line
#print axioms CubicProjectiveClosure.omitted_determinant
