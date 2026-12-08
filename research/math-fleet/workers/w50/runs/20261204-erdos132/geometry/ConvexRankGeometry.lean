import Mathlib

namespace Erdos132.ConvexRankGeometry

def eqn (u v w x y : ℝ) : ℝ := x^2+y^2+u*x+v*y+w

/-- Three noncollinear pins determine the coefficients of a normalized circle equation. -/
theorem circle_from_three {u v w u' v' w' a b c d e f : ℝ}
    (det : (c-a)*(f-b)-(d-b)*(e-a) ≠ 0)
    (one : eqn u v w a b = eqn u' v' w' a b)
    (two : eqn u v w c d = eqn u' v' w' c d)
    (three : eqn u v w e f = eqn u' v' w' e f) :
    u=u' ∧ v=v' ∧ w=w' := by
  unfold eqn at one two three
  have ab : (c-a)*(u-u')+(d-b)*(v-v')=0 := by linear_combination two-one
  have ac : (e-a)*(u-u')+(f-b)*(v-v')=0 := by linear_combination three-one
  have xu : ((c-a)*(f-b)-(d-b)*(e-a))*(u-u')=0 := by
    linear_combination (f-b)*ab-(d-b)*ac
  have xv : ((c-a)*(f-b)-(d-b)*(e-a))*(v-v')=0 := by
    linear_combination (c-a)*ac-(e-a)*ab
  have h := sub_eq_zero.mp ((mul_eq_zero.mp xu).resolve_left det)
  have k := sub_eq_zero.mp ((mul_eq_zero.mp xv).resolve_left det)
  refine ⟨h,k,?_⟩
  rw [h,k] at one
  linarith

/-- Two points on the same side with their pin distances interchanged
belong to one circle with the two pins. -/
theorem swapped_spokes_circle {a x y z t : ℝ} (ha : 0<a) (hy : 0<y) (ht : 0<t)
    (left : (x+a)^2+y^2=(z-a)^2+t^2) (right : (x-a)^2+y^2=(z+a)^2+t^2) :
    ∃ v : ℝ, eqn 0 v (-a^2) (-a) 0=0 ∧ eqn 0 v (-a^2) a 0=0 ∧
      eqn 0 v (-a^2) x y=0 ∧ eqn 0 v (-a^2) z t=0 := by
  have sameX : a*(x+z)=0 := by linear_combination (left-right)/4
  have pair : x+z=0 := (mul_eq_zero.mp sameX).resolve_left (ne_of_gt ha)
  have hx : z = -x := by linarith
  rw [hx] at left
  have sq : y^2=t^2 := by nlinarith [left]
  have id : (y-t)*(y+t)=0 := by linear_combination sq
  have sameY : y=t := sub_eq_zero.mp ((mul_eq_zero.mp id).resolve_right (by linarith))
  refine ⟨(a^2-x^2-y^2)/y,?_,?_,?_,?_⟩
  · unfold eqn
    ring
  · unfold eqn
    ring
  · unfold eqn
    field_simp [ne_of_gt hy] <;> ring
  · rw [hx,←sameY]
    unfold eqn
    field_simp [ne_of_gt hy] <;> ring

theorem opposite_sides {a b c d p q r s ac bd : ℝ}
    (diag₁ : ac=a+c) (diag₂ : bd=b+d)
    (ab : p<a+b) (cd : q<c+d) (ad : r<a+d) (bc : s<b+c) :
    p+q<ac+bd ∧ r+s<ac+bd := by constructor <;> linarith

theorem positive_cut {A B x P Q : ℝ} (hA : 0<A) (hB : 0<B)
    (up : 0<A*x+P) (down : 0< -B*x+Q) : 0<B*P+A*Q := by
  nlinarith [mul_pos hB up, mul_pos hA down]

/-- Half-angles express the Euclidean chord square without a square root. -/
theorem squared_chord_half_angle (a b R : ℝ) :
    (R*Real.cos (2*a)-R*Real.cos (2*b))^2+(R*Real.sin (2*a)-R*Real.sin (2*b))^2 =
    (2*R*Real.sin (b-a))^2 := by
  calc
    _ = 2*R^2*(1-Real.cos (2*b-2*a)) := by
      rw [Real.cos_sub]
      linear_combination R^2*(Real.sin_sq_add_cos_sq (2*a)) + R^2*(Real.sin_sq_add_cos_sq (2*b))
    _ = _ := by
      rw [show 2*b-2*a=2*(b-a) by ring, Real.cos_two_mul]
      linear_combination (-4*R^2)*(Real.sin_sq_add_cos_sq (b-a))

theorem positive_chord_half_angle {a b R : ℝ} (hr : 0<R) (hab : a<b) (hba : b-a<Real.pi) :
    0<2*R*Real.sin (b-a) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hab) hba
  positivity

/-- Ptolemy's equation for four circular chords in their cyclic order. -/
theorem circle_ptolemy (a b c d R : ℝ) :
    (2*R*Real.sin (c-a))*(2*R*Real.sin (d-b)) =
    (2*R*Real.sin (b-a))*(2*R*Real.sin (d-c))+
    (2*R*Real.sin (d-a))*(2*R*Real.sin (c-b)) := by
  simp only [Real.sin_sub]
  ring

#print axioms squared_chord_half_angle
#print axioms positive_chord_half_angle
#print axioms circle_ptolemy

#print axioms circle_from_three
#print axioms swapped_spokes_circle
#print axioms opposite_sides
#print axioms positive_cut
end Erdos132.ConvexRankGeometry
