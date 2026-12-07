import HeptagonAxisArithmetic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

namespace Erdos132.HeptagonAxis

/-- For a nontrivial seventh root the trace z+z⁻¹ satisfies this cubic. -/
theorem trace_seven {K : Type*} [Field K] (z t : K) (period : z^7=1) (nontrivial : z≠1)
    (trace : z*t=z^2+1) : t^3+t^2-2*t-1=0 := by
  have nz : z≠0 := by
    intro e
    simp [e] at period
  have sum : z^6+z^5+z^4+z^3+z^2+z+1=0 := by
    have product : (z-1)*(z^6+z^5+z^4+z^3+z^2+z+1)=0 := by
      calc _ = z^7-1 := by ring
           _ = 0 := by rw [period,sub_self]
    exact (mul_eq_zero.mp product).resolve_left (sub_ne_zero.mpr nontrivial)
  have product : z^3*(t^3+t^2-2*t-1)=0 := by
    calc _ = (z*t)^3 + z*(z*t)^2 - 2*z^2*(z*t) - z^3 := by ring
         _ = z^6+z^5+z^4+z^3+z^2+z+1 := by rw [trace]; ring
         _ = 0 := sum
  exact (mul_eq_zero.mp product).resolve_left (pow_ne_zero 3 nz)

variable {K : Type*} [Field K] [CharZero K]

def eval (t : K) (u : Coeff) : K := u.a + u.b*t + u.c*t^2

/-- Algebraic squared spoke value when the old vertices are unit phases.
    Physically x and y are the two conjugate coordinates of the new point. -/
def spoke (x y a : K) : K := 1+x*y-x/a-y*a

theorem equal_spokes_axis {x y a b : K} (ha : a≠0) (hb : b≠0) (different : a≠b)
    (same : spoke x y a=spoke x y b) : x=y*a*b := by
  have h : (a-b)*(x-y*a*b)=0 := by
    unfold spoke at same
    field_simp [ha,hb] at same
    linear_combination same
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr different))

theorem on_axis (s r a : K) (hr : r≠0) (ha : a≠0) :
    spoke (s*r) (s/r) a=1+s^2-s*(a/r+r/a) := by
  unfold spoke
  field_simp [hr,ha]
  ring

theorem eval_sub (t : K) (u v : Coeff) : eval t (sub u v)=eval t u-eval t v := by
  simp only [eval,sub,Int.cast_sub]
  ring

theorem eval_add (t : K) (u v : Coeff) : eval t (add u v)=eval t u+eval t v := by
  simp only [eval,add,Int.cast_add]
  ring

theorem eval_mul (t : K) (ht : t^3+t^2-2*t-1=0) (u v : Coeff) :
    eval t (mul u v)=eval t u*eval t v := by
  calc
    eval t (mul u v) = eval t u*eval t v -
        ((u.c : K)*v.c*t + u.b*v.c+u.c*v.b-u.c*v.c)*(t^3+t^2-2*t-1) := by
      simp [eval,mul]
      ring
    _ = _ := by rw [ht]; ring

theorem nonzero_of_norm (t : K) (ht : t^3+t^2-2*t-1=0) (u : Coeff) (h : NonzeroNorm u) :
    eval t u≠0 := by
  intro zero
  obtain ⟨hn,hb,hc⟩ := h
  have z : eval t (mul u (adj u))=0 := by rw [eval_mul t ht,zero,zero_mul]
  simp only [eval,hb,hc,Int.cast_zero,zero_mul,add_zero] at z
  exact hn (Int.cast_inj.mp z)

theorem two_distances_force_vertex (t s : K) (ht : t^3+t^2-2*t-1=0)
    (i h : Fin 4) (j l : Fin 3) (order : i<h) (distinct : j≠l)
    (separated : eval t (angles h)≠eval t (angles i))
    (first : 1+s^2-s*eval t (angles i)=2-eval t (old j))
    (second : 1+s^2-s*eval t (angles h)=2-eval t (old l)) : s=1 := by
  let u := eval t (old l)-eval t (old j)
  let v := eval t (angles h)-eval t (angles i)
  have ratio : s*v=u := by dsimp [u,v]; linear_combination first-second
  have f : s^2-s*eval t (angles i)+(eval t (old j)-1)=0 := by linear_combination first
  have residual_zero : eval t (residual i h j l)=0 := by
    simp only [residual,eval_add,eval_sub,eval_mul t ht]
    change u*u-u*v*eval t (angles i)+(eval t (old j)-eval t one)*(v*v)=0
    have unit : eval t one=1 := by simp [eval,one]
    rw [unit,←ratio]
    calc
      _ = v^2 * (s^2-s*eval t (angles i)+(eval t (old j)-1)) := by ring
      _ = 0 := by rw [f,mul_zero]
  rcases complete i h j l order distinct with same|impossible
  · have eq := congrArg (eval t) same
    simp only [eval_sub] at eq
    have vne : v≠0 := sub_ne_zero.mpr separated
    have product : (s-1)*v=0 := by
      calc
        _ = s*v-v := by ring
        _ = 0 := by rw [ratio,show u=v from eq,sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_right vne)
  · exact False.elim (nonzero_of_norm t ht _ impossible residual_zero)

end Erdos132.HeptagonAxis
#print axioms Erdos132.HeptagonAxis.two_distances_force_vertex
