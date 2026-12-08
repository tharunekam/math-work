import Mathlib

namespace Erdos132.ObserverMotion

abbrev Vec := ℝ × ℝ

def dot (x y : Vec) : ℝ := x.1*y.1+x.2*y.2

theorem planar_gram (a b c : Vec) :
    dot a a*dot b b*dot c c+2*dot a b*dot a c*dot b c-
    dot a a*(dot b c)^2-dot b b*(dot a c)^2-dot c c*(dot a b)^2=0 := by
  unfold dot
  ring

theorem not_three_velocities {a b c : Vec} {L : ℝ} (pos : 0<L)
    (aa : dot a a=L) (bb : dot b b=L) (cc : dot c c=L)
    (ab : 2*dot a b=L) (ac : 2*dot a c=L) (bc : 2*dot b c=L) : False := by
  have h₁ : dot a b=L/2 := by linarith
  have h₂ : dot a c=L/2 := by linarith
  have h₃ : dot b c=L/2 := by linarith
  have h := planar_gram a b c
  rw [aa,bb,cc,h₁,h₂,h₃] at h
  nlinarith [pow_pos pos 3]

/-- A quadratic form which is affine on the unit circle is a scalar form. -/
theorem circle_scalar {a b c u v w : ℝ}
    (h : ∀ x y : ℝ, x^2+y^2=1 → a*x^2+2*b*x*y+c*y^2=u*x+v*y+w) :
    a=c ∧ b=0 ∧ u=0 ∧ v=0 := by
  have h₁ := h 1 0 (by norm_num)
  have h₂ := h (-1) 0 (by norm_num)
  have h₃ := h 0 1 (by norm_num)
  have h₄ := h 0 (-1) (by norm_num)
  have h₅ := h (3/5) (4/5) (by norm_num)
  norm_num at h₁ h₂ h₃ h₄ h₅
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem similarity_scale {r k x y : ℝ} (constant : r+x=k*r+y)
    (linearPart : x=k*y) : (k-1)*(y-r)=0 := by
  linear_combination constant - linearPart

/-- A line meets the fixed squared-distance circle in at most two transverse ordinates. -/
theorem two_offsets {x y z c : ℝ} (one : (x-c)^2=(z-c)^2)
    (two : (y-c)^2=(z-c)^2) (xz : x ≠ z) (yz : y ≠ z) : x=y := by
  have eq₁ : (x-z)*(x+z-2*c)=0 := by linear_combination one
  have eq₂ : (y-z)*(y+z-2*c)=0 := by linear_combination two
  have hx := (mul_eq_zero.mp eq₁).resolve_left (sub_ne_zero.mpr xz)
  have hy := (mul_eq_zero.mp eq₂).resolve_left (sub_ne_zero.mpr yz)
  linarith

#print axioms planar_gram
#print axioms not_three_velocities
#print axioms circle_scalar
#print axioms similarity_scale
#print axioms two_offsets
end Erdos132.ObserverMotion
