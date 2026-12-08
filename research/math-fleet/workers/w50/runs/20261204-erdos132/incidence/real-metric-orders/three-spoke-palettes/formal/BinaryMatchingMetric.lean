import BinaryMatchingTable
import ThreeSpokeAlgebra
import Mathlib.Tactic

namespace Erdos132.BinaryMatching
open Erdos132.PlanarGram

noncomputable def rt (m : Model) : ℝ := Real.sqrt (rad m:ℝ)
noncomputable def ev (m : Model) (a : N) : ℝ := (a.1:ℝ)+(a.2:ℝ)*rt m
theorem rt_sq (m : Model) : (rt m)^2=(rad m:ℝ) := Real.sq_sqrt (by cases m <;> norm_num [rad])
@[simp] theorem ev_num (m : Model) (q : ℚ) : ev m (num q)=(q:ℝ) := by simp [ev,num]
@[simp] theorem ev_plus (m : Model) (a b : N) : ev m (plus a b)=ev m a+ev m b := by
  simp [ev,plus] <;> ring
@[simp] theorem ev_minus (m : Model) (a b : N) : ev m (minus a b)=ev m a-ev m b := by
  simp [ev,minus] <;> ring
@[simp] theorem ev_times (m : Model) (a b : N) : ev m (times m a b)=ev m a*ev m b := by
  simp only [ev,times,Rat.cast_add,Rat.cast_mul]
  linear_combination -((a.2:ℝ)*(b.2:ℝ))*rt_sq m

theorem ev_norm (m : Model) (a : N) :
    ev m a*((a.1:ℝ)-(a.2:ℝ)*rt m)=(norm m a:ℝ) := by
  simp only [ev,norm,Rat.cast_sub,Rat.cast_pow,Rat.cast_mul]
  linear_combination -((a.2:ℝ)^2)*rt_sq m

theorem ev_div (m : Model) (a b : N) (hn : norm m b≠0) : ev m (divN m a b)=ev m a/ev m b := by
  have nz : (norm m b:ℝ)≠0 := by exact_mod_cast hn
  have eq := ev_norm m b
  have ne : ev m b≠0 := by intro h; rw [h,zero_mul] at eq; exact nz eq.symm
  rw [divN,ev_times]
  have inv : ev m (b.1/norm m b,-b.2/norm m b)=1/ev m b := by
    change ((b.1/norm m b:ℚ):ℝ)+((-b.2/norm m b:ℚ):ℝ)*rt m=1/ev m b
    push_cast
    field_simp [nz,ne]
    first | linear_combination eq | linear_combination -eq
  rw [inv]
  ring

theorem agree_true {m : Model} {a b : N} (yes : ev m a=ev m b) : agree m a b=true := by
  have z : ev m (minus a b)=0 := by simp [yes]
  have q := ev_norm m (minus a b)
  rw [z,zero_mul] at q
  apply decide_eq_true
  exact_mod_cast q.symm

theorem ev_den (m : Model) (r s h : N) :
    ev m (den m r s h)=4*ev m r*ev m s-(ev m r+ev m s-ev m h)^2 := by
  simp [den,gg] <;> ring
theorem ev_ne_zero {m : Model} {a : N} (hn : norm m a≠0) : ev m a≠0 := by
  intro zero
  have h := ev_norm m a
  rw [zero,zero_mul] at h
  exact hn (by exact_mod_cast h.symm)

noncomputable def place (o a b : Plane) (x y : ℝ) : Plane := o+x • (a-o)+y • (b-o)
theorem place_apply (o a b : Plane) (x y : ℝ) (i : Fin 2) :
    place o a b x y i=o i+x*(a i-o i)+y*(b i-o i) := rfl

theorem metric (o a b : Plane) (i j k l : ℝ) :
    sqDist (place o a b i j) (place o a b k l)=
      sqDist o a*(i-k)^2+(sqDist o a+sqDist o b-sqDist a b)*(i-k)*(j-l)+sqDist o b*(j-l)^2 := by
  simp only [sqDist_coords,place_apply]
  ring

theorem reconstruct (o a b x : Plane) (r s h d e f : ℝ)
    (hr : sqDist o a=r) (hs : sqDist o b=s) (hh : sqDist a b=h)
    (dx : sqDist x o=d) (ex : sqDist x a=e) (fx : sqDist x b=f)
    (nondeg : 4*r*s-(r+s-h)^2≠0) :
    place o a b
      ((2*s*(r+d-e)-(r+s-h)*(s+d-f))/(4*r*s-(r+s-h)^2))
      ((2*r*(s+d-f)-(r+s-h)*(r+d-e))/(4*r*s-(r+s-h)^2))=x := by
  subst r; subst s; subst h; subst d; subst e; subst f
  ext i
  rw [place_apply]
  field_simp [nondeg]
  fin_cases i <;> simp only [sqDist_coords] <;> ring

noncomputable def physical (m : Model) (o a b : Plane) (p : P) :=
  place o a b (ev m p.1) (ev m p.2)

theorem transform (m : Model) (o a b : Plane) (p q z : P) (A B : N) :
    physical m o a b (pall p (pall (scale m A (psub q p)) (scale m B (psub z p))))=
    place (physical m o a b p) (physical m o a b q) (physical m o a b z) (ev m A) (ev m B) := by
  ext i
  simp only [physical,place_apply,pall,scale,psub,ev_plus,ev_minus,ev_times]
  ring

theorem physical_coordinate (m : Model) (o a b : Plane) (p q z : P) (r s h D E F : N)
    (x : Plane) (hr : sqDist (physical m o a b p) (physical m o a b q)=ev m r)
    (hs : sqDist (physical m o a b p) (physical m o a b z)=ev m s)
    (hh : sqDist (physical m o a b q) (physical m o a b z)=ev m h)
    (hx : sqDist x (physical m o a b p)=ev m D) (hy : sqDist x (physical m o a b q)=ev m E)
    (hz : sqDist x (physical m o a b z)=ev m F) (denom : norm m (den m r s h)≠0) :
    physical m o a b (coordinate m p q z r s h D E F)=x := by
  have ne := ev_ne_zero denom
  rw [ev_den] at ne
  unfold coordinate
  rw [transform]
  simp only [ev_div _ _ _ denom,gg,ev_minus,ev_plus,ev_times,ev_num,ev_den,Rat.cast_ofNat]
  simp only [←mul_assoc]
  exact reconstruct _ _ _ x _ _ _ _ _ _ hr hs hh hx hy hz ne

theorem physical_dist (m : Model) (g : Mask) (o a b : Plane) (p q : P)
    (hr : sqDist o a=ev m (side m g 0 1)) (hs : sqDist o b=ev m (side m g 0 2))
    (hh : sqDist a b=ev m (side m g 1 2)) :
    sqDist (physical m o a b p) (physical m o a b q)=ev m (distN m g p q) := by
  simp only [physical,metric,distN,gg,ev_plus,ev_minus,ev_times,hr,hs,hh]
  ring

#print axioms reconstruct
#print axioms physical_coordinate
#print axioms physical_dist
end Erdos132.BinaryMatching
