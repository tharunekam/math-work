module
public import AnchorGram
public import Mathlib.Tactic.FieldSimp

public section
namespace Erdos132.Seven

open Erdos132.PlanarGram

/-- Centered normalized coordinate along an edge of squared length a. -/
@[expose] noncomputable def squareChart (o u : Plane) (a : ℝ) (z : Plane) : ℝ :=
  (sqDist o z - sqDist u z)/(2*a)

/-- Three square anchors determine coordinates on the entire plane.
The scale factor relating normalized squared separations to physical
squared distances is the squared side length. -/
theorem square_chart_distance (o u v : Plane) {a : ℝ} (ha : 0 < a)
    (hou : sqDist o u = a) (hov : sqDist o v = a) (huv : sqDist u v = 2*a)
    (z w : Plane) :
    a * ((squareChart o u a z - squareChart o u a w)^2 +
        (squareChart o v a z - squareChart o v a w)^2) = sqDist z w := by
  have h := pair_residual o u v z w
  rw [hou,hov,huv] at h
  simp only [residual,ipCode] at h
  unfold squareChart
  rw [← sub_div, ← sub_div]
  field_simp
  apply mul_left_cancel₀ (a := a) ha.ne'
  linarith only [h]

/-- The full squared-distance pattern fixes all eight coordinates of
the four corners in the centered normalized chart. -/
theorem square_chart_corners (o u v w : Plane) {a : ℝ} (ha : 0 < a)
    (hou : sqDist o u = a) (hov : sqDist o v = a) (huv : sqDist u v = 2*a)
    (how : sqDist o w = 2*a) (huw : sqDist u w = a) (hvw : sqDist v w = a) :
    (squareChart o u a o = -(1/2) ∧ squareChart o v a o = -(1/2)) ∧
    (squareChart o u a u = 1/2 ∧ squareChart o v a u = -(1/2)) ∧
    (squareChart o u a v = -(1/2) ∧ squareChart o v a v = 1/2) ∧
    (squareChart o u a w = 1/2 ∧ squareChart o v a w = 1/2) := by
  have self (p : Plane) : sqDist p p = 0 := by simp [sqDist]
  have comm (p q : Plane) : sqDist p q = sqDist q p := by simp only [sqDist,dist_comm p q]
  have huo := (comm u o).trans hou
  have hvo := (comm v o).trans hov
  have hvu := (comm v u).trans huv
  simp only [squareChart,self,hou,hov,huv,how,huw,hvw,huo,hvo,hvu]
  field_simp
  simp
  ring_nf
  simp

end Erdos132.Seven

#print axioms Erdos132.Seven.square_chart_distance
#print axioms Erdos132.Seven.square_chart_corners
