import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos132.FourCrossHeight

/-- Four equal upper-half-plane cross distances force a strict bound on the two
normalized differences in height. The hypotheses are the four coefficients of
the squared-distance equation after independently changing the two signs. -/
theorem normalized (C X p q u v h k : ℝ) (hc : 2<C) (hu : 0<u) (hv : 0<v)
    (hn : h≠0) (kn : k≠0)
    (bar : X^2+p^2+q^2+u^2+h^2+v^2+k^2=C*u*v)
    (left : 2*X*p=(C*v-2*u)*h)
    (right : 2*X*q= -((C*u-2*v)*k))
    (cross : 2*p*q= -(C*h*k)) :
    (h/u)^2+(k/v)^2<1 := by
  let a := C*v-2*u
  let b := C*u-2*v
  have l : 2*X*p=a*h := left
  have r : 2*X*q= -(b*k) := right
  have t : (2*C*X^2-a*b)*(h*k)=0 := by
    calc
      _ = (2*X*p)*(2*X*q)+(2*C*X^2)*(h*k) := by rw [l,r]; ring
      _ = 2*X^2*(2*p*q+C*h*k) := by ring
      _ = 0 := by rw [cross]; ring
  have tz := (mul_eq_zero.mp t).resolve_right (mul_ne_zero hn kn)
  have xid : 2*C*X^2=a*b := by linarith only [tz]
  have cup := mul_pos (sub_pos.mpr hc) hu
  have cvp := mul_pos (sub_pos.mpr hc) hv
  have xnz : X≠0 := by
    intro xz
    have az : a*h=0 := by rw [← l,xz] <;> ring
    have bz : b*k=0 := by rw [xz] at r; linarith only [r]
    have aq := (mul_eq_zero.mp az).resolve_right hn
    have bq := (mul_eq_zero.mp bz).resolve_right kn
    dsimp only [a,b] at aq bq
    nlinarith only [aq,bq,cup,cvp]
  have cp : 0<C := by linarith
  have ab : 0<a*b := by
    rw [← xid]
    exact mul_pos (mul_pos (by norm_num) cp) (sq_pos_of_ne_zero xnz)
  have signs : 0<a ∧ 0<b := by
    rcases (mul_pos_iff.mp ab) with hpos|hneg
    · exact hpos
    · obtain ⟨an,bn⟩ := hneg
      dsimp only [a,b] at an bn
      exfalso
      nlinarith only [an,bn,cup,cvp]
  obtain ⟨ap,bp⟩ := signs
  have pid0 : a*(2*b*p^2-C*a*h^2)=0 := by
    calc
      _ = 2*(a*b)*p^2-C*(a*h)^2 := by ring
      _ = 0 := by rw [← xid,← l]; ring
  have qid0 : b*(2*a*q^2-C*b*k^2)=0 := by
    have neg : b*k= -(2*X*q) := by linarith only [r]
    calc
      _ = 2*(a*b)*q^2-C*(b*k)^2 := by ring
      _ = 0 := by rw [← xid,neg]; ring
  have pid : 2*b*p^2=C*a*h^2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp pid0).resolve_left ap.ne')
  have qid : 2*a*q^2=C*b*k^2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp qid0).resolve_left bp.ne')
  have poly : (C^2-4)*(C*v*a*h^2+C*u*b*k^2-u*v*a*b)=0 := by
    dsimp only [a,b] at xid pid qid ⊢
    linear_combination
      2*C*(C*v-2*u)*(C*u-2*v)*bar -
      (C*v-2*u)*(C*u-2*v)*xid - C*(C*v-2*u)*pid - C*(C*u-2*v)*qid
  have c4 : 0<C^2-4 := by
    nlinarith only [mul_pos (sub_pos.mpr hc) (show 0<C+2 by linarith)]
  have balance := (mul_eq_zero.mp poly).resolve_left c4.ne'
  have identity : a*b*(u^2*v^2-v^2*h^2-u^2*k^2)=2*v^3*a*h^2+2*u^3*b*k^2 := by
    dsimp only [a,b] at balance ⊢
    linear_combination -(u*v)*balance
  have hs := sq_pos_of_ne_zero hn
  have ks := sq_pos_of_ne_zero kn
  have pos : 0<a*b*(u^2*v^2-v^2*h^2-u^2*k^2) := by
    rw [identity]
    positivity
  have bound := (mul_pos_iff_of_pos_left ab).mp pos
  have den : 0<u^2*v^2 := by positivity
  calc
    _ = (h^2*v^2+k^2*u^2)/(u^2*v^2) := by field_simp [hu.ne',hv.ne'] <;> ring
    _ < 1 := (div_lt_one den).mpr (by linarith only [bound])

def equation (C X p q u v h k i j : ℝ) : Prop :=
  (X+i*p-j*q)^2+(u+i*h)^2+(v+j*k)^2=C*(u+i*h)*(v+j*k)

theorem four_signs (C X p q u v h k : ℝ) (hc : 2<C) (hu : 0<u) (hv : 0<v)
    (hn : h≠0) (kn : k≠0)
    (pp : equation C X p q u v h k 1 1) (pm : equation C X p q u v h k 1 (-1))
    (mp : equation C X p q u v h k (-1) 1) (mm : equation C X p q u v h k (-1) (-1)) :
    (h/u)^2+(k/v)^2<1 := by
  unfold equation at pp pm mp mm
  apply normalized C X p q u v h k hc hu hv hn kn
  · linear_combination (1/4 : ℝ)*pp + (1/4 : ℝ)*pm + (1/4 : ℝ)*mp + (1/4 : ℝ)*mm
  · linear_combination (1/4 : ℝ)*pp + (1/4 : ℝ)*pm - (1/4 : ℝ)*mp - (1/4 : ℝ)*mm
  · linear_combination -(1/4 : ℝ)*pp + (1/4 : ℝ)*pm - (1/4 : ℝ)*mp + (1/4 : ℝ)*mm
  · linear_combination -(1/4 : ℝ)*pp + (1/4 : ℝ)*pm + (1/4 : ℝ)*mp - (1/4 : ℝ)*mm

/-- A ratio at least four cannot coexist with an opposite ratio at least sixteen. -/
theorem exclude (x y : ℝ) (h : x^2+y^2<1)
    (hx : (3/5:ℝ)^2≤x^2) (hy : (15/17:ℝ)^2≤y^2) : False := by
  norm_num at hx hy
  linarith

end Erdos132.FourCrossHeight
#print axioms Erdos132.FourCrossHeight.normalized
#print axioms Erdos132.FourCrossHeight.four_signs
#print axioms Erdos132.FourCrossHeight.exclude
