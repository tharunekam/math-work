prelude
import Init.Grind.Ring.Field
import Init.Grind.Ring.CommSolver

/-! Homogeneous-coordinate identities for the nonconcurrent-row chart of
the four-point-line grid. Covectors and point representatives use the same
three-coordinate type. A nonzero cross product distinguishes projective
points, even when their chosen representatives use different scalings. -/

namespace FourPointLines.ProjectiveChart

open Lean.Grind

universe u

structure Triple (K : Type u) where
  x : K
  y : K
  z : K

private theorem triple_eq {K : Type u} {p q : Triple K}
    (hx : p.x = q.x) (hy : p.y = q.y) (hz : p.z = q.z) : p = q := by
  cases p
  cases q
  cases hx
  cases hy
  cases hz
  rfl

section Ring

variable {K : Type u} [CommRing K]

def origin : Triple K := ⟨0, 0, 0⟩

def scale (a : K) (p : Triple K) : Triple K := ⟨a*p.x, a*p.y, a*p.z⟩

def evaluate (line point : Triple K) : K :=
  line.x * point.x + line.y * point.y + line.z * point.z

/-- The intersection of two covectors, or the joining line of two points. -/
def cross (p q : Triple K) : Triple K :=
  ⟨p.y*q.z-p.z*q.y, p.z*q.x-p.x*q.z, p.x*q.y-p.y*q.x⟩

def determinant (p q r : Triple K) : K := evaluate p (cross q r)

def coordinates (xRow yRow infinityRow p : Triple K) : Triple K :=
  ⟨evaluate xRow p, evaluate yRow p, evaluate infinityRow p⟩

/-- Incidence with either defining line holds at their cross-product mark. -/
theorem mark_incident (row column : Triple K) :
    evaluate row (cross row column) = 0 ∧ evaluate column (cross row column) = 0 := by
  constructor <;> dsimp [evaluate, cross] <;> grind

/-- The line joining two row marks on one column is their column times its
incidence scalar. This identity works before choosing an affine chart. -/
theorem joining_marks (row other column : Triple K) :
    cross (cross row column) (cross other column) =
      scale (evaluate row (cross other column)) column := by
  apply triple_eq <;> dsimp [cross, evaluate, scale] <;> grind

/-- A mark lies off another row if the two projective marks on their common
column are different. This derives the needed nonincidence from the grid. -/
theorem mark_off_other_row (row other column : Triple K)
    (distinct : cross (cross row column) (cross other column) ≠ origin) :
    evaluate row (cross other column) ≠ 0 := by
  intro h
  apply distinct
  rw [joining_marks, h]
  apply triple_eq <;> dsimp [scale, origin] <;> grind

/-- Three line evaluations multiply the collinearity determinant by the
determinant of the three row covectors. -/
theorem chart_determinant (xRow yRow infinityRow p q r : Triple K) :
    determinant (coordinates xRow yRow infinityRow p)
      (coordinates xRow yRow infinityRow q) (coordinates xRow yRow infinityRow r) =
      determinant xRow yRow infinityRow * determinant p q r := by
  dsimp [determinant, coordinates, evaluate, cross]
  grind

/-- For the mark on yRow, the chart places it on the horizontal coordinate
axis, away from the origin, and gives it a nonzero affine denominator. -/
theorem axis_mark_coordinates (xRow yRow infinityRow column : Triple K)
    (offX : cross (cross xRow column) (cross yRow column) ≠ origin)
    (finite : cross (cross infinityRow column) (cross yRow column) ≠ origin) :
    let p := coordinates xRow yRow infinityRow (cross yRow column)
    p.x ≠ 0 ∧ p.y = 0 ∧ p.z ≠ 0 :=
  ⟨mark_off_other_row _ _ _ offX, (mark_incident yRow column).1,
    mark_off_other_row _ _ _ finite⟩

end Ring

section Field

variable {K : Type u} [Field K]

/-- A nondegenerate row frame preserves and reflects collinearity. -/
theorem collinear_iff (xRow yRow infinityRow p q r : Triple K)
    (frame : determinant xRow yRow infinityRow ≠ 0) :
    determinant (coordinates xRow yRow infinityRow p)
      (coordinates xRow yRow infinityRow q) (coordinates xRow yRow infinityRow r) = 0 ↔
      determinant p q r = 0 := by
  rw [chart_determinant]
  constructor
  · intro h
    let d := determinant xRow yRow infinityRow
    let t := determinant p q r
    have hi : Inv.inv d * d = 1 := Field.inv_mul_cancel frame
    change t = 0
    calc
      t = (Inv.inv d * d) * t := by rw [hi, Semiring.one_mul]
      _ = Inv.inv d * (d * t) := Semiring.mul_assoc _ _ _
      _ = 0 := by rw [show d * t = 0 from h, Semiring.mul_zero]
  · intro h
    rw [h, Semiring.mul_zero]

/-- Rescale a finite homogeneous point to last coordinate one. -/
def affineRepresentative (p : Triple K) : Triple K := scale (Inv.inv p.z) p

theorem affine_denominator (p : Triple K) (finite : p.z ≠ 0) :
    (affineRepresentative p).z = 1 := Field.inv_mul_cancel finite

/-- Normalizing the marked horizontal intercept yields a genuine nonzero
abscissa. Neither nonincidence scalar is assumed as a coordinate premise. -/
theorem finite_axis_intercept (xRow yRow infinityRow column : Triple K)
    (offX : cross (cross xRow column) (cross yRow column) ≠ origin)
    (finite : cross (cross infinityRow column) (cross yRow column) ≠ origin) :
    let p := coordinates xRow yRow infinityRow (cross yRow column)
    let a := affineRepresentative p
    a.x ≠ 0 ∧ a.y = 0 ∧ a.z = 1 := by
  let p := coordinates xRow yRow infinityRow (cross yRow column)
  obtain ⟨hx, hy, hz⟩ := axis_mark_coordinates xRow yRow infinityRow column offX finite
  change (affineRepresentative p).x ≠ 0 ∧ (affineRepresentative p).y = 0 ∧
    (affineRepresentative p).z = 1
  refine ⟨?_, ?_, affine_denominator p hz⟩
  · intro h
    apply hx
    have hu : p.z * Inv.inv p.z = 1 := Field.mul_inv_cancel hz
    change Inv.inv p.z * p.x = 0 at h
    change p.x = 0
    calc
      p.x = (p.z * Inv.inv p.z) * p.x := by rw [hu, Semiring.one_mul]
      _ = p.z * (Inv.inv p.z * p.x) := Semiring.mul_assoc _ _ _
      _ = 0 := by rw [h, Semiring.mul_zero]
  · change Inv.inv p.z * p.y = 0
    rw [show p.y = 0 from hy, Semiring.mul_zero]

end Field

#print axioms mark_incident
#print axioms joining_marks
#print axioms mark_off_other_row
#print axioms chart_determinant
#print axioms axis_mark_coordinates
#print axioms collinear_iff
#print axioms affine_denominator
#print axioms finite_axis_intercept

end FourPointLines.ProjectiveChart
