import FourSpokeChart
import IntegerPolynomialTape

namespace Erdos132.FourSpokeTapeChart
open Erdos132.IntegerPolynomialTape
open scoped ComplexConjugate

@[simp] theorem eval_zp {R : Type*} [CommRing R] (z : R) (j : ℕ) : val z (zp j)=z^j := by
  induction j with
  | zero => simp [zp,val]
  | succ j ih =>
    change val z (0::zp j)=z^(j+1)
    simp [val,ih,pow_succ,mul_comm]

@[simp] theorem eval_phase {R : Type*} [CommRing R] (z w : R) : eval z w phase=w := by simp [phase,eval,val]
@[simp] theorem eval_scalar {R : Type*} [CommRing R] (z w : R) (a : Row) :
    eval z w (scalar a)=val z a := by simp [scalar,eval]
@[simp] theorem eval_rowSub {R : Type*} [CommRing R] (z : R) (a b : Row) :
    val z (rowSub a b)=val z a-val z b := by simp [rowSub,neg,sub_eq_add_neg]
@[simp] theorem val_one {R : Type*} [CommRing R] (z : R) : val z one=1 := by simp [one,val]

@[simp] theorem eval_den {R : Type*} [CommRing R] (z : R) (m : ℕ) :
    val z (den m)=FourSpokeChart.den m z := by simp [den,FourSpokeChart.den,delta,front]
@[simp] theorem eval_hue {R : Type*} [CommRing R] (z w : R) (m h : ℕ) :
    eval z w (hue m h)=(FourSpokeChart.hue m z h).eval w := by
  by_cases hh : h<m/2 <;> simp [hue,FourSpokeChart.hue,hh,neg,val] <;> ring
@[simp] theorem eval_cx {R : Type*} [CommRing R] (z w : R) (m i j k : ℕ) :
    eval z w (cx m i j k)=(FourSpokeChart.cx m z i j k).eval w := by
  simp [cx,FourSpokeChart.cx,front]
@[simp] theorem eval_cy {R : Type*} [CommRing R] (z w : R) (m i j k : ℕ) :
    eval z w (cy m i j k)=(FourSpokeChart.cy m z i j k).eval w := by
  simp [cy,FourSpokeChart.cy,delta]
@[simp] theorem eval_sx {R : Type*} [CommRing R] (z w : R) (m t : ℕ) :
    eval z w (sx m t)=(FourSpokeChart.sx m z t).eval w := by
  by_cases h : t<m <;> simp [sx,FourSpokeChart.sx,h,pow_two]
@[simp] theorem eval_sy {R : Type*} [CommRing R] (z w : R) (m t : ℕ) :
    eval z w (sy m t)=(FourSpokeChart.sy m z t).eval w := by
  by_cases h : t<m <;> simp [sy,FourSpokeChart.sy,h]
@[simp] theorem eval_eq {R : Type*} [CommRing R] (z w : R) (m i j k t h : ℕ) :
    eval z w (equation m i j k t h)=(FourSpokeChart.equation m z i j k t h).eval w := by
  simp [equation,FourSpokeChart.equation,pow_two]
@[simp] theorem eval_center {R : Type*} [CommRing R] (z w : R) (m i j k : ℕ) :
    eval z w (center m i j k)=(FourSpokeChart.center m z i j k).eval w := by
  simp [center,FourSpokeChart.center]
@[simp] theorem eval_outside {R : Type*} [CommRing R] (z w : R) (m i j k : ℕ) :
    eval z w (outside m i j k)=(FourSpokeChart.outside m z i j k).eval w := by
  simp [outside,FourSpokeChart.outside,pow_two]

theorem cut_admissible {m : ℕ} {z w : ℂ} (root : z^m=1) (wn : w≠0) (away : w^(2*m)≠1) (a : Cut) :
    eval z w (cut a)≠0 := by
  have rootPow (j : ℕ) : (z^j)^m=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,root,one_pow]
  cases a with
  | zero => simpa [cut] using wn
  | linear j =>
    intro e
    have q : w=z^j := by simpa [cut] using e
    apply away
    rw [q,Nat.mul_comm 2 m,pow_mul,rootPow,one_pow]
  | negative j =>
    intro e
    have h : w+z^j=0 := by simpa [cut] using e
    have q : w= -(z^j) := by linear_combination h
    apply away
    rw [q,pow_mul,neg_sq,←pow_mul,Nat.mul_comm 2 m,pow_mul,rootPow,one_pow]
  | square j =>
    intro e
    have q : w^2=z^j := by simpa [cut,pow_two] using e
    apply away
    rw [pow_mul,q,rootPow]

theorem cuts_admissible {m : ℕ} {z w : ℂ} (root : z^m=1) (wn : w≠0) (away : w^(2*m)≠1)
    (a : List Cut) : eval z w (cuts a)≠0 := by
  induction a with
  | nil => simp [cuts]
  | cons h t ih => simpa [cuts] using mul_ne_zero (cut_admissible root wn away h) ih

end Erdos132.FourSpokeTapeChart
#print axioms Erdos132.FourSpokeTapeChart.eval_eq
#print axioms Erdos132.FourSpokeTapeChart.cuts_admissible
