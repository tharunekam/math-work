import Mathlib

namespace Erdos132.FourSpokeChart
open Polynomial
open scoped ComplexConjugate

variable {R : Type*} [CommRing R]

def den (m : ℕ) (z : R) : R :=
  (1-z^(m-1))*(1-z^2)-(1-z)*(1-z^(m-2))

noncomputable def hue (m : ℕ) (z : R) (h : ℕ) : R[X] :=
  if h < m/2 then C (2-z^(h+1)-z^(m-(h+1)))*X
  else C (-z^(m-(h-m/2)))+C 2*X-C (z^(h-m/2))*X^2

noncomputable def cx (m : ℕ) (z : R) (i j k : ℕ) : R[X] :=
  (hue m z j-hue m z i)*C (1-z^2)-(hue m z k-hue m z i)*C (1-z)
noncomputable def cy (m : ℕ) (z : R) (i j k : ℕ) : R[X] :=
  (hue m z k-hue m z i)*C (1-z^(m-1))-(hue m z j-hue m z i)*C (1-z^(m-2))

noncomputable def sx (m : ℕ) (z : R) (t : ℕ) : R[X] :=
  if t < m then C (den m z*z^t)*X else C (den m z*z^(t-m))*X^2
noncomputable def sy (m : ℕ) (z : R) (t : ℕ) : R[X] :=
  if t < m then C (den m z*z^(m-t))*X else C (den m z*z^(m-(t-m)))

noncomputable def equation (m : ℕ) (z : R) (i j k t h : ℕ) : R[X] :=
  (cx m z i j k-sx m z t)*(cy m z i j k-sy m z t)-C (den m z)^2*X*hue m z h
noncomputable def center (m : ℕ) (z : R) (i j k : ℕ) : R[X] := cx m z i j k*cy m z i j k
noncomputable def outside (m : ℕ) (z : R) (i j k : ℕ) : R[X] :=
  center m z i j k-(C (den m z)*X)^2
noncomputable def forbidden (m : ℕ) (z : R) (i j k : ℕ) : R[X] :=
  X*(X^(2*m)-1)*center m z i j k*outside m z i j k

noncomputable def site (m : ℕ) (z w : ℂ) (t : ℕ) : ℂ :=
  if t < m then z^t else w*z^(t-m)
noncomputable def old (m : ℕ) (z w : ℂ) (h : ℕ) : ℝ :=
  if h < m/2 then dist 1 (z^(h+1)) else dist 1 (w*z^(h-m/2))

private theorem conj_unit {z : ℂ} (unit : ‖z‖=1) : z*conj z=1 := by
  rw [Complex.mul_conj',unit]
  norm_num

private theorem sq (x y : ℂ) : (dist x y:ℂ)^2=(x-y)*(conj x-conj y) := by
  rw [←map_sub,Complex.dist_eq,Complex.mul_conj']

private theorem conj_pow {m : ℕ} (hm : 0 < m) {z : ℂ} (prim : IsPrimitiveRoot z m)
    (j : ℕ) (hj : j≤m) : conj (z^j)=z^(m-j) := by
  have unit : ‖z‖=1 := prim.norm'_eq_one (by omega)
  have nz : z≠0 := by intro e;rw [e,norm_zero] at unit;norm_num at unit
  apply mul_left_cancel₀ (pow_ne_zero j nz)
  rw [conj_unit (by rw [norm_pow,unit,one_pow]),←pow_add,Nat.add_sub_of_le hj,prim.pow_eq_one]

theorem den_ne {m : ℕ} (hm : 3≤m) {z : ℂ} (prim : IsPrimitiveRoot z m) : den m z≠0 := by
  have nz : z≠0 := by
    intro e
    have h:=prim.pow_eq_one
    rw [e,zero_pow (by omega : m≠0)] at h
    exact zero_ne_one h
  have o : z≠1 := prim.ne_one (by omega)
  have two : z^2≠1 := prim.pow_ne_one_of_pos_of_lt (by decide) (by omega)
  have neg : z+1≠0 := by intro e;apply two;linear_combination (z-1)*e
  have inv (t : ℕ) (h : t≤m) : z^(m-t)=(z^t)⁻¹ := by
    apply mul_right_cancel₀ (pow_ne_zero t nz)
    rw [←pow_add,Nat.sub_add_cancel h,prim.pow_eq_one,inv_mul_cancel₀ (pow_ne_zero t nz)]
  have fact : den m z*z^2=-(z-1)^3*(z+1) := by
    rw [den,inv 1 (by omega),inv 2 (by omega),pow_one]
    field_simp [nz] <;> ring
  intro err
  rw [err,zero_mul] at fact
  exact (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 (sub_ne_zero.mpr o))) neg) fact.symm

theorem hue_eval {m : ℕ} (hm : 3≤m) {z w : ℂ} (prim : IsPrimitiveRoot z m)
    (wu : ‖w‖=1) (h : ℕ) (hh : h < m+m/2) :
    (hue m z h).eval w=w*(old m z w h:ℂ)^2 := by
  have formula (a : ℂ) (ha : ‖a‖=1) : (dist 1 a:ℂ)^2=2-a-conj a := by
    rw [sq,map_one]
    linear_combination conj_unit ha
  by_cases b : h < m/2
  · have unit : ‖z^(h+1)‖=1 := by rw [norm_pow,prim.norm'_eq_one (by omega),one_pow]
    simp only [hue,old,if_pos b,eval_mul,eval_C,eval_X,formula _ unit,conj_pow (by omega) prim _ (by omega)]
    ring
  · have unit : ‖w*z^(h-m/2)‖=1 := by
      rw [norm_mul,wu,norm_pow,prim.norm'_eq_one (by omega),one_pow,one_mul]
    simp only [hue,old,if_neg b,eval_sub,eval_add,eval_mul,eval_C,eval_X,eval_pow,
      formula _ unit,map_mul,conj_pow (by omega) prim _ (by omega)]
    linear_combination (z^(m-(h-m/2)))*(conj_unit wu)

theorem coordinates {m : ℕ} (hm : 3≤m) {z w x : ℂ} (prim : IsPrimitiveRoot z m)
    (wu : ‖w‖=1) (i j k : ℕ) (hi : i < m+m/2) (hj : j < m+m/2) (hk : k < m+m/2)
    (a : dist x 1=old m z w i) (b : dist x z=old m z w j) (c : dist x (z^2)=old m z w k) :
    (cx m z i j k).eval w=den m z*(w*x) ∧
    (cy m z i j k).eval w=den m z*(w*conj x) := by
  have obs (t h : ℕ) (ht : t≤m) (hh : h < m+m/2) (e : dist x (z^t)=old m z w h) :
      w*(x*conj x+1-x*z^(m-t)-conj x*z^t)=(hue m z h).eval w := by
    rw [hue_eval hm prim wu h hh,←e,sq,conj_pow (by omega) prim t ht]
    have one : z^t*z^(m-t)=1 := by rw [←pow_add,Nat.add_sub_of_le ht,prim.pow_eq_one]
    linear_combination -w*one
  have a':=obs 0 i (by omega) hi (by simpa using a)
  have b':=obs 1 j (by omega) hj (by simpa using b)
  have c':=obs 2 k (by omega) hk c
  simp only [Nat.sub_zero,pow_zero,pow_one,prim.pow_eq_one,mul_one] at a' b' c'
  have one : (1-z^(m-1))*(w*x)+(1-z)*(w*conj x)=(hue m z j).eval w-(hue m z i).eval w := by
    linear_combination b'-a'
  have two : (1-z^(m-2))*(w*x)+(1-z^2)*(w*conj x)=(hue m z k).eval w-(hue m z i).eval w := by
    linear_combination c'-a'
  constructor <;> simp only [cx,cy,eval_sub,eval_mul,eval_C] <;> rw [←one,←two] <;> unfold den <;> ring

theorem physical_equation {m : ℕ} (hm : 3≤m) {z w x : ℂ} (prim : IsPrimitiveRoot z m)
    (wu : ‖w‖=1) (i j k t h : ℕ) (ht : t < 2*m) (hh : h < m+m/2)
    (coord : (cx m z i j k).eval w=den m z*(w*x) ∧
             (cy m z i j k).eval w=den m z*(w*conj x))
    (e : dist x (site m z w t)=old m z w h) : (equation m z i j k t h).eval w=0 := by
  have ex : (sx m z t).eval w=den m z*w*site m z w t := by
    by_cases b : t < m <;> simp [sx,site,b] <;> ring
  have ey : (sy m z t).eval w=den m z*w*conj (site m z w t) := by
    by_cases b : t < m
    · simp only [sy,site,if_pos b,eval_mul,eval_C,eval_X,conj_pow (by omega) prim t (by omega)]
      ring
    · simp only [sy,site,if_neg b,eval_C,map_mul,conj_pow (by omega) prim (t-m) (by omega)]
      linear_combination -(den m z*z^(m-(t-m)))*(conj_unit wu)
  simp only [equation,eval_sub,eval_mul,eval_pow,eval_C,eval_X,coord.1,coord.2,ex,ey,
    hue_eval hm prim wu h hh,←e,sq]
  ring

theorem admissible {m : ℕ} (hm : 3≤m) {z w x : ℂ} (prim : IsPrimitiveRoot z m) (wu : ‖w‖=1)
    (phase : w^(2*m)≠1) (nc : x≠0) (oc : ‖x‖≠1) (i j k : ℕ)
    (coord : (cx m z i j k).eval w=den m z*(w*x) ∧
             (cy m z i j k).eval w=den m z*(w*conj x)) :
    (forbidden m z i j k).eval w≠0 := by
  have wn : w≠0 := by intro e;rw [e,norm_zero] at wu;norm_num at wu
  have nn : conj x≠0 := by simpa using nc
  have un : x*conj x-1≠0 := by
    intro e
    rw [Complex.mul_conj'] at e
    have real : ‖x‖^2=1 := by exact_mod_cast (sub_eq_zero.mp e)
    exact oc (by nlinarith [norm_nonneg x])
  have o : (outside m z i j k).eval w=(den m z*w)^2*(x*conj x-1) := by
    simp only [outside,center,eval_sub,eval_mul,eval_pow,eval_C,eval_X,coord.1,coord.2]
    ring
  have c : (center m z i j k).eval w≠0 := by
    simp only [center,eval_mul,coord.1,coord.2]
    exact mul_ne_zero (mul_ne_zero (den_ne hm prim) (mul_ne_zero wn nc))
      (mul_ne_zero (den_ne hm prim) (mul_ne_zero wn nn))
  simp only [forbidden,eval_mul,eval_sub,eval_pow,eval_one,eval_X,o]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero wn (sub_ne_zero.mpr phase)) c)
    (mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (den_ne hm prim) wn)) un)

end Erdos132.FourSpokeChart
#print axioms Erdos132.FourSpokeChart.den_ne
#print axioms Erdos132.FourSpokeChart.hue_eval
#print axioms Erdos132.FourSpokeChart.coordinates
#print axioms Erdos132.FourSpokeChart.physical_equation
#print axioms Erdos132.FourSpokeChart.admissible
