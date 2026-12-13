import Mathlib

namespace Fleet661CoupledFans

theorem norm_expansion (P Q x y u v s t : ℤ)
    (hx : x^2+y^2=P*s) (hu : u^2+v^2=Q*t) :
    (Q*x-P*u)^2+(Q*y-P*v)^2=P*Q*(Q*s+P*t-2*(x*u+y*v)) := by
  calc
    _ = Q^2*(x^2+y^2)+P^2*(u^2+v^2)-2*P*Q*(x*u+y*v) := by ring
    _ = _ := by rw [hx,hu]; ring

theorem radial_collision (P Q s t t' x y u v u' v' : ℤ)
    (h : Q*s+P*t-2*(x*u+y*v)=Q*s+P*t'-2*(x*u'+y*v')) :
    P*(t-t')=2*(x*(u-u')+y*(v-v')) := by linarith

theorem content_divides (P t t' g x y u v : ℤ)
    (h : P*(t-t')=2*((g*x)*u+(g*y)*v)) :
    2*g ∣ P*(t-t') := by
  refine ⟨x*u+y*v, ?_⟩
  rw [h]
  ring

theorem dot_square_bound (x y u v : ℝ) :
    (x*u+y*v)^2 ≤ (x^2+y^2)*(u^2+v^2) := by
  nlinarith [sq_nonneg (x*v-y*u)]

end Fleet661CoupledFans
