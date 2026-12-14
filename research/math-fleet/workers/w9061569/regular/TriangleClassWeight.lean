import Mathlib

namespace Erdos552

def triangleClassWeight (p : Bool) (x : ℝ) : ℝ :=
  if p then 1+x else -1

def triangleClassCost (p q : Bool) (x y : ℝ) : ℝ :=
  if p && q then 2*(1+x+y) else 0

theorem triangle_class_weighted
    (p q r : Bool) (x y z : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1) :
    2*(triangleClassWeight p x+triangleClassWeight q y+triangleClassWeight r z) ≤
      triangleClassCost p q x y+triangleClassCost q r y z+triangleClassCost r p z x := by
  cases p <;> cases q <;> cases r <;>
    simp [triangleClassWeight, triangleClassCost] <;> linarith

theorem triangle_class_weighted_sum {ι : Type*} (s : Finset ι)
    (p q r : ι → Bool) (x y z : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1)
    (hy : ∀ i ∈ s, 0 ≤ y i ∧ y i ≤ 1)
    (hz : ∀ i ∈ s, 0 ≤ z i ∧ z i ≤ 1) :
    (∑ i ∈ s, 2*(triangleClassWeight (p i) (x i)+triangleClassWeight (q i) (y i)
      +triangleClassWeight (r i) (z i))) ≤
    ∑ i ∈ s, (triangleClassCost (p i) (q i) (x i) (y i)
      +triangleClassCost (q i) (r i) (y i) (z i)
      +triangleClassCost (r i) (p i) (z i) (x i)) := by
  exact Finset.sum_le_sum (fun i hi => triangle_class_weighted
    (p i) (q i) (r i) (x i) (y i) (z i) (hx i hi).1 (hx i hi).2
    (hy i hi).1 (hy i hi).2 (hz i hi).1 (hz i hi).2)

noncomputable def triangleProfileEnd (p q : ℝ) : ℝ :=
  ((p+q)/6)*(1/3-(p+q)/6)+p/16+q/24

theorem triangle_profile_cut_endpoint (p q : ℝ) (hp : p ≤ 1) :
    triangleProfileEnd p q ≤ 61/576 := by
  unfold triangleProfileEnd
  nlinarith only [hp,sq_nonneg ((p+q)/6-7/24)]

theorem triangle_profile_all_cuts (p q r : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (1-r)*triangleProfileEnd p q+r*triangleProfileEnd (1-p) (1-q) ≤ 61/576 := by
  have h0 := triangle_profile_cut_endpoint p q hp'
  have h1 := triangle_profile_cut_endpoint (1-p) (1-q) (by linarith)
  have hm0 := mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr h0)
  have hm1 := mul_nonneg hr (sub_nonneg.mpr h1)
  nlinarith only [hm0,hm1]

theorem triangle_profile_jensen_square (p q r : ℝ) :
    (p+q)^2/36+p*r/8+q*r/12
      +(17/144*p^2+7/72*q^2+5/48*r^2)/2
      -3*(17/144*p+7/72*q+5/48*r)^2/(2*(23/72)) =
    (283/13248)*(p-r-(346/283)*(q-r))^2+(1/13584)*(q-r)^2 := by ring

theorem triangle_profile_jensen (p q r : ℝ) :
    3*(17/144*p+7/72*q+5/48*r)^2/(2*(23/72)) ≤
      (p+q)^2/36+p*r/8+q*r/12+(17/144*p^2+7/72*q^2+5/48*r^2)/2 := by
  have h := triangle_profile_jensen_square p q r
  have h1 : 0 ≤ (283/13248 : ℝ)*(p-r-(346/283)*(q-r))^2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  have h2 : 0 ≤ (1/13584 : ℝ)*(q-r)^2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  linarith only [h,h1,h2]

theorem triangle_profile_strict_separation :
    (61/576 : ℝ) < 23/216 ∧
    (2*(17/144)+7/72-5/48 : ℝ)=11/48 ∧
    (3*(1/6)^2+4*(1/6)*(1/6)+(1/6)^2 : ℝ)=2/9 ∧
    (11/48 : ℝ)-2/9=1/144 := by norm_num

theorem triangle_profile_finite_threshold (d : ℝ) (hd : 14080 < d) :
    (5/(2*d))*(22/81) < (1/144)^2 := by
  have hd' : 0 < 2*d := by linarith
  have h : (5 : ℝ)*(22/81) < (1/144)^2*(2*d) := by nlinarith only [hd]
  calc
    5/(2*d)*(22/81) = (5*(22/81))/(2*d) := by ring
    _ < (1/144)^2 := (div_lt_iff₀ hd').2 h

end Erdos552

#print axioms Erdos552.triangle_class_weighted
#print axioms Erdos552.triangle_class_weighted_sum
#print axioms Erdos552.triangle_profile_cut_endpoint
#print axioms Erdos552.triangle_profile_all_cuts
#print axioms Erdos552.triangle_profile_jensen_square
#print axioms Erdos552.triangle_profile_jensen
#print axioms Erdos552.triangle_profile_strict_separation
#print axioms Erdos552.triangle_profile_finite_threshold
