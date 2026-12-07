import PlanarGram
import Mathlib

namespace Erdos132.CircleRowMoments
open Finset Erdos132.PlanarGram
open scoped Classical

noncomputable def dot (u v : Plane) : ℝ := u 0*v 0+u 1*v 1
noncomputable def doubleAngle (u : Plane) : Plane := !₂[(u 0)^2-(u 1)^2,2*u 0*u 1]
noncomputable def total (C : Finset Plane) (f : Plane→Plane) : Plane :=
  !₂[∑x∈C,(f x) 0,∑x∈C,(f x) 1]
noncomputable def first (C : Finset Plane) (a : Plane) : ℝ := ∑x∈C,sqDist x a
noncomputable def second (C : Finset Plane) (a : Plane) : ℝ := ∑x∈C,(sqDist x a)^2

theorem dot_zero (u : Plane) : dot u 0=0 := by simp [dot,PiLp.zero_apply]

theorem dot_sum (C : Finset Plane) (f : Plane→Plane) (a : Plane) :
    (∑x∈C,dot a (f x))=dot a (total C f) := by
  change (∑x∈C,a 0*(f x) 0+a 1*(f x) 1) =
    a 0*(∑x∈C,(f x) 0)+a 1*(∑x∈C,(f x) 1)
  rw [sum_add_distrib,Finset.mul_sum,Finset.mul_sum]

theorem squared (x a : Plane) :
    sqDist x a=sqDist x 0+sqDist a 0-2*dot a x := by
  simp only [sqDist_coords,PiLp.zero_apply,sub_zero,dot]
  ring

theorem double_dot (x a : Plane) :
    2*(dot a x)^2=sqDist x 0*sqDist a 0+dot (doubleAngle a) (doubleAngle x) := by
  simp only [sqDist_coords,PiLp.zero_apply,sub_zero]
  change 2*(a 0*x 0+a 1*x 1)^2=((x 0)^2+(x 1)^2)*((a 0)^2+(a 1)^2)+
    (((a 0)^2-(a 1)^2)*((x 0)^2-(x 1)^2)+(2*a 0*a 1)*(2*x 0*x 1))
  ring

theorem shell_first (C : Finset Plane) (a : Plane) (R : ℝ)
    (radius : ∀x∈C,sqDist x 0=R) :
    first C a=(C.card:ℝ)*(R+sqDist a 0)-2*dot a (total C id) := by
  calc
    _=∑x∈C,((R+sqDist a 0)-2*dot a (id x)) := sum_congr rfl (fun x hx=>by
      change sqDist x a=(R+sqDist a 0)-2*dot a x
      rw [squared x a,radius x hx])
    _=_ := by
      rw [sum_sub_distrib,←Finset.mul_sum,dot_sum]
      simp [nsmul_eq_mul]

theorem shell_second (C : Finset Plane) (a : Plane) (R : ℝ)
    (radius : ∀x∈C,sqDist x 0=R) :
    second C a=(C.card:ℝ)*((R+sqDist a 0)^2+2*R*sqDist a 0)-
      4*(R+sqDist a 0)*dot a (total C id)+2*dot (doubleAngle a) (total C doubleAngle) := by
  have formula (x : Plane) (hx : x∈C) :
      (sqDist x a)^2=((R+sqDist a 0)^2+2*R*sqDist a 0)-
        (4*(R+sqDist a 0))*dot a (id x)+2*dot (doubleAngle a) (doubleAngle x) := by
    have q := double_dot x a
    rw [radius x hx] at q
    rw [squared x a,radius x hx]
    change (R+sqDist a 0-2*dot a x)^2=_-_*dot a x+_
    linear_combination 2*q
  calc
    _=∑x∈C,(((R+sqDist a 0)^2+2*R*sqDist a 0)-
      (4*(R+sqDist a 0))*dot a (id x)+2*dot (doubleAngle a) (doubleAngle x)) :=
        sum_congr rfl formula
    _=_ := by
      rw [sum_add_distrib,sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,dot_sum,dot_sum]
      simp [nsmul_eq_mul]

/-- A positive replacement in the distance row gives mutually impossible
second and fourth moment identities once the shell has at least four sites. -/
theorem scalar_obstruction {m : ℕ} (many : 4≤m) {r s e : ℝ}
    (rp : 0<r) (sn : 0≤s) (ep : 0<e) (reach : e≤s+r)
    (two : e^2=(m:ℝ)*(s^2-r^2))
    (four : e^4=((m:ℝ)*(s^2-r^2))*(s^2+5*r^2)) : False := by
  rw [←two] at four
  have e2 : 0<e^2 := sq_pos_of_pos ep
  have cancel : e^2*(e^2)=e^2*(s^2+5*r^2) := by nlinarith only [four]
  have exactLength := mul_left_cancel₀ e2.ne' cancel
  have mm : (4:ℝ)≤(m:ℝ) := by exact_mod_cast many
  have growth : 0≤s^2-r^2 := by
    by_contra! h
    have sign := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℝ)≤m) h.le
    linarith only [two,e2,sign]
  have bound := mul_le_mul_of_nonneg_right mm growth
  have sqUpper : s^2≤3*r^2 := by linarith only [bound,two,exactLength]
  have reachSq := (sq_le_sq₀ ep.le (add_nonneg sn rp.le)).mpr reach
  have lower : 2*r≤s := by
    by_contra! h
    have bad := mul_lt_mul_of_pos_right h rp
    nlinarith only [reachSq,exactLength,bad]
  have lowerSq := (sq_le_sq₀ (by positivity : 0≤2*r) sn).mpr lower
  nlinarith only [sqUpper,lowerSq,sq_pos_of_pos rp]

end Erdos132.CircleRowMoments
#print axioms Erdos132.CircleRowMoments.shell_first
#print axioms Erdos132.CircleRowMoments.shell_second
#print axioms Erdos132.CircleRowMoments.scalar_obstruction
