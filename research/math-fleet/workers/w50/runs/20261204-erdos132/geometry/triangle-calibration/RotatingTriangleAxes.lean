import Mathlib

namespace Erdos132.RotatingTriangleAxes

def norm (x y : ℝ) : ℝ := x^2 + x*y + y^2

def D (t : ℝ) : ℝ := 1 + 3*t^2

theorem denominator_pos (t : ℝ) : 0 < D t := by
  unfold D
  positivity

theorem direction_norm (t : ℝ) : norm (1-t) (2*t) = D t := by
  unfold norm D
  ring

theorem rotation_preserves (x y : ℝ) : norm (-x-y) x = norm x y := by
  unfold norm
  ring

/-- Both triangles give the three squared spokes in reverse cyclic order.
The displayed coordinates are multiplied by D. -/
theorem six_spokes (t x : ℝ) :
    norm (x*(1-t)-D t) (x*(2*t)) =
        D t*(D t+x^2-2*x) ∧
    norm (x*(1-t)+D t) (x*(2*t)-D t) =
        D t*(D t+x^2-(-1+3*t)*x) ∧
    norm (x*(1-t)) (x*(2*t)+D t) =
        D t*(D t+x^2-(-1-3*t)*x) ∧
    norm (x*(1-t)-(1-2*t-3*t^2)) (x*(2*t)-4*t) =
        D t*(D t+x^2-2*x) ∧
    norm (x*(1-t)+(1-2*t-3*t^2)+4*t) (x*(2*t)-(1-2*t-3*t^2)) =
        D t*(D t+x^2-(-1-3*t)*x) ∧
    norm (x*(1-t)-4*t) (x*(2*t)+(1-2*t-3*t^2)+4*t) =
        D t*(D t+x^2-(-1+3*t)*x) := by
  unfold norm D
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem on_same_axis (t x y : ℝ) :
    norm (x*(1-t)-y*(1-t)) (x*(2*t)-y*(2*t)) = D t*(x-y)^2 := by
  unfold norm D
  ring

theorem on_rotated_axes (t x y : ℝ) :
    norm (x*(1-t)+y*(1-t)+y*(2*t)) (x*(2*t)-y*(1-t)) =
      D t*(x^2+x*y+y^2) := by
  unfold norm D
  ring

theorem one_old_monic {D₀ a x L : ℝ} (h : D₀+x^2-a*x=L) :
    x^2-a*x+(D₀-L)=0 := by linarith

theorem two_spokes_recover {D₀ a b x L M : ℝ} (ab : b ≠ a)
    (hL : D₀+x^2-a*x=L) (hM : D₀+x^2-b*x=M) :
    x=(L-M)/(b-a) := by
  apply (eq_div_iff (sub_ne_zero.mpr ab)).2
  linear_combination hL - hM

theorem first_triangle_recovers (D₀ X Y B : ℝ) :
    let a := B-(2*X+Y)
    let b := B+X-Y
    let c := B+X+2*Y
    (b-a=3*X ∧ c-b=3*Y) ∧
      (X^2+X*Y+Y^2=D₀*(B-D₀) →
        norm (b-a) (c-b)=3*D₀*(a+b+c-3*D₀)) := by
  dsimp [norm]
  constructor
  · constructor <;> ring
  · intro h
    linear_combination 9*h

#print axioms six_spokes
#print axioms on_rotated_axes
#print axioms two_spokes_recover
#print axioms first_triangle_recovers

end Erdos132.RotatingTriangleAxes
