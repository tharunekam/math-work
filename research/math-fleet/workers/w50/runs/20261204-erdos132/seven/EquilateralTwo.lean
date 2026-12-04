module
public import AnchorGram
public section

namespace Erdos132.Seven
open Erdos132.PlanarGram

private theorem root_three (y : ℝ) (hy : 2 < y) (h : y^2-3*y=0) : y=3 := by
  have hz : y * (y-3) = 0 := by nlinarith only [h]
  have hy0 : y ≠ 0 := by linarith
  linarith [(mul_eq_zero.mp hz).resolve_left hy0]

/-- Possible rare-distance polynomials for every extension code of an
equilateral triangle when the frequent squared lengths are 1 and 2. -/
theorem equilateral_two_single (y d e f : ℝ) (hy : 2 < y)
    (hd : d = 1 ∨ d = 2 ∨ d = y) (he : e = 1 ∨ e = 2 ∨ e = y)
    (hf : f = 1 ∨ f = 2 ∨ f = y)
    (h : residual 1 1 1 (ipCode 1 d e) (ipCode 1 d f) d = 0) :
    y = 3 ∨ y^2 - 4*y + 1 = 0 ∨ y^2 - 5*y + 1 = 0 ∨ y^2 - 6*y + 3 = 0 := by
  rcases hd with rfl | rfl | rfl <;> rcases he with rfl | rfl | rfl <;>
    rcases hf with rfl | rfl | rfl <;> simp only [residual,ipCode] at h <;>
    ring_nf at h <;> first
      | exact False.elim (by linarith)
      | exact Or.inl (root_three _ hy (by linarith only [h]))
      | exact Or.inr (Or.inl (by linarith))
      | exact Or.inr (Or.inr (Or.inl (by linarith)))
      | exact Or.inr (Or.inr (Or.inr (by linarith)))

/-- No fourth anchor with all of its squared distances in {1,2} extends
a unit equilateral triple. This excludes the entire triangle branch from a
four-anchor seven-site counterexample at ratio 2. -/
theorem equilateral_two_no_anchor (o u v z : Plane)
    (ou : sqDist o u = 1) (ov : sqDist o v = 1) (uv : sqDist u v = 1)
    (oz : sqDist o z = 1 ∨ sqDist o z = 2)
    (uz : sqDist u z = 1 ∨ sqDist u z = 2)
    (vz : sqDist v z = 1 ∨ sqDist v z = 2) : False := by
  have h := extension_residual o u v z
  rw [ou,ov,uv] at h
  rcases oz with h₀ | h₀ <;> rcases uz with h₁ | h₁ <;> rcases vz with h₂ | h₂ <;>
    rw [h₀,h₁,h₂] at h <;> norm_num [residual,ipCode] at h

end Erdos132.Seven
#print axioms Erdos132.Seven.equilateral_two_single
#print axioms Erdos132.Seven.equilateral_two_no_anchor
