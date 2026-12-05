import AnchorGram
import Mathlib.Tactic

namespace Erdos132.Seven
open Erdos132.PlanarGram

/-- Determinant-cleared first three anchor equations for a four-letter code. -/
def fourCodeF (a b c d0 d1 d2 : ℝ) : ℝ :=
  residual a b c (ipCode a d0 d1) (ipCode b d0 d2) d0

/-- The fourth anchor's distance constraint. Anchor edges are ordered
a=01, b=02, c=12, d=03, e=13, f=23. -/
def fourCodeG (a b c d e f d0 d1 d2 d3 : ℝ) : ℝ :=
  residual a b c (ipCode a d0 d1 - ipCode a d e)
    (ipCode b d0 d2 - ipCode b d f) d3

theorem four_code_vanish (o u v w z : Plane) :
    fourCodeF (sqDist o u) (sqDist o v) (sqDist u v)
      (sqDist o z) (sqDist u z) (sqDist v z) = 0 ∧
    fourCodeG (sqDist o u) (sqDist o v) (sqDist u v)
      (sqDist o w) (sqDist u w) (sqDist v w)
      (sqDist o z) (sqDist u z) (sqDist v z) (sqDist w z) = 0 := by
  constructor
  · exact extension_residual o u v z
  · have h := pair_residual o u v z w
    rw [show sqDist z w = sqDist w z by simp only [sqDist,dist_comm z w]] at h
    exact h

/-- If the anchor Gram determinant is nonzero, equal three-letter codes
belong to the same site. This is the injectivity step in the finite search. -/
theorem code_injective_of_det (o u v z t : Plane)
    (hdet : 4*sqDist o u*sqDist o v-(sqDist o u+sqDist o v-sqDist u v)^2 ≠ 0)
    (h0 : sqDist o z = sqDist o t) (h1 : sqDist u z = sqDist u t)
    (h2 : sqDist v z = sqDist v t) : z = t := by
  have h := pair_residual o u v z t
  rw [h0,h1,h2] at h
  simp only [residual,ipCode] at h
  have hh : (4*sqDist o u*sqDist o v-(sqDist o u+sqDist o v-sqDist u v)^2) *
      sqDist z t = 0 := by linarith only [h]
  have hz := (mul_eq_zero.mp hh).resolve_left hdet
  have hd : dist z t ^ 2 = 0 := by simpa only [sqDist] using hz
  exact dist_eq_zero.mp ((sq_eq_zero_iff).mp hd)

end Erdos132.Seven
#print axioms Erdos132.Seven.four_code_vanish
#print axioms Erdos132.Seven.code_injective_of_det
