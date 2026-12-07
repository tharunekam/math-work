import ProjectiveChart
import MelchiorIntersections

/-! Translate the homogeneous collinearities of a grid into its explicit
affine column, direction and outer-diagonal equations. -/

namespace FourPointLines.ProjectiveIncidences

open Lean.Grind
open ProjectiveChart
open MelchiorIntersections

universe u

section Ring

variable {K : Type u} [CommRing K]

def point (x y : K) : Triple K := ⟨x, y, 1⟩
def direction (s t : K) : Triple K := ⟨s, t, 0⟩

/-- Homogeneous incidence survives independent rescalings of representatives. -/
theorem rescale_determinant (a b c : K) (p q r : Triple K) :
    determinant (scale a p) (scale b q) (scale c r) =
      (a*b*c)*determinant p q r := by
  dsimp [scale, determinant, evaluate, cross]
  grind

/-- This equivalence translates three finite marked points into the
column equation used by the affine obstruction. -/
theorem column_iff (a b x y : K) :
    determinant (point a 0) (point 0 b) (point x y) = 0 ↔
      onColumn a b x y := by
  dsimp [point, determinant, evaluate, cross, onColumn]
  constructor <;> intro h <;> grind

/-- The direction of a line through two finite axis intercepts. -/
theorem shared_direction_equation (a b s t : K) :
    determinant (point a 0) (direction s t) (point 0 b) = a*t + s*b := by
  dsimp [point, direction, determinant, evaluate, cross]
  grind

/-- The line through a given horizontal-axis point and a direction at infinity. -/
theorem diagonal_equation (j x y s t : K) :
    determinant (point j 0) (direction s t) (point x y) = s*y-t*(x-j) := by
  dsimp [point, direction, determinant, evaluate, cross]
  grind

end Ring

section Field

variable {K : Type u} [Field K]

private theorem cancel {s x y : K} (hs : s ≠ 0) (h : s*x = s*y) : x = y := by
  have hi := Field.inv_mul_cancel hs
  calc
    x = (Inv.inv s * s)*x := by rw [hi, Semiring.one_mul]
    _ = Inv.inv s * (s*x) := Semiring.mul_assoc _ _ _
    _ = Inv.inv s * (s*y) := congrArg (Inv.inv s * ·) h
    _ = (Inv.inv s * s)*y := (Semiring.mul_assoc _ _ _).symm
    _ = y := by rw [hi, Semiring.one_mul]

/-- Two homogeneous axis chords with the same nonvertical direction give the
cross-multiplied intercept equality. Using the two diagonals at each middle
column supplies the six such equations in the five-column obstruction. -/
theorem matched_intercepts (a b a' b' s t : K) (hs : s ≠ 0)
    (column : determinant (point a 0) (direction s t) (point 0 b) = 0)
    (diagonal : determinant (point a' 0) (direction s t) (point 0 b') = 0) :
    a*b' = a'*b := by
  rw [shared_direction_equation] at column diagonal
  apply cancel hs
  grind

/-- A marked outer diagonal through (j,0), sharing the direction of a
column with intercepts a,b, satisfies the desired affine parallel equation. -/
theorem parallel_through_mark (a b j x y s t : K) (hs : s ≠ 0)
    (column : determinant (point a 0) (direction s t) (point 0 b) = 0)
    (diagonal : determinant (point j 0) (direction s t) (point x y) = 0) :
    onParallel a b j x y := by
  rw [shared_direction_equation] at column
  rw [diagonal_equation] at diagonal
  unfold onParallel
  apply cancel hs
  grind

/-- Normalizing all three affine inputs preserves zero determinants. -/
theorem normalize_finite_triple (p q r : Triple K) (h : determinant p q r = 0) :
    determinant (affineRepresentative p) (affineRepresentative q) (affineRepresentative r) = 0 := by
  unfold affineRepresentative
  rw [rescale_determinant, h, Semiring.mul_zero]

/-- Zero determinants are likewise preserved when only the finite first
and last inputs are normalized and the middle direction stays homogeneous. -/
theorem normalize_chord (p q r : Triple K) (h : determinant p q r = 0) :
    determinant (affineRepresentative p) q (affineRepresentative r) = 0 := by
  have scaleOne : scale 1 q = q := by
    cases q
    unfold scale
    simp only [Semiring.one_mul]
  unfold affineRepresentative
  calc
    determinant (scale (Inv.inv p.z) p) q (scale (Inv.inv r.z) r) =
      determinant (scale (Inv.inv p.z) p) (scale 1 q) (scale (Inv.inv r.z) r) := by rw [scaleOne]
    _ = _ := rescale_determinant _ _ _ _ _ _
    _ = 0 := by rw [h, Semiring.mul_zero]

/-- A finite homogeneous point has precisely the affine representative
specified by its ordered pair from ProjectiveChart. -/
theorem point_of_affine_pair (p : Triple K) (hp : p.z ≠ 0) :
    point (affinePair p).1 (affinePair p).2 = affineRepresentative p := by
  have hz := affine_denominator p hp
  cases h : affineRepresentative p with
  | mk x y z =>
    change point (affineRepresentative p).x (affineRepresentative p).y = ⟨x,y,z⟩
    rw [h] at hz ⊢
    change z = 1 at hz
    rw [hz]
    rfl

end Field

#print axioms rescale_determinant
#print axioms column_iff
#print axioms shared_direction_equation
#print axioms diagonal_equation
#print axioms matched_intercepts
#print axioms parallel_through_mark
#print axioms normalize_finite_triple
#print axioms normalize_chord
#print axioms point_of_affine_pair

end FourPointLines.ProjectiveIncidences
