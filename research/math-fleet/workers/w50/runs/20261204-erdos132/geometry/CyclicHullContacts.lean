import Mathlib

namespace Erdos132.CyclicHullContacts
open Real Finset
open scoped BigOperators

/-- A circle whose center is a convex combination of its marked sites is the
only disk of that radius centered at a point within that radius of every mark.
Coordinates are relative to the circumcenter. -/
theorem unit_disk_centers {ι : Type*} (S : Finset ι) (w X Y : ι → ℝ)
    (weight : ∀ i ∈ S, 0 ≤ w i) (total : ∑ i ∈ S, w i = 1)
    (meanX : ∑ i ∈ S, w i * X i = 0) (meanY : ∑ i ∈ S, w i * Y i = 0)
    (on_circle : ∀ i ∈ S, X i ^ 2 + Y i ^ 2 = 1)
    (u v : ℝ) (disks : ∀ i ∈ S, (u-X i)^2+(v-Y i)^2 ≤ 1) :
    u=0 ∧ v=0 := by
  have pointwise : ∀ i ∈ S, w i * (u^2+v^2) ≤
      (w i*X i)*(2*u) + (w i*Y i)*(2*v) := by
    intro i hi
    have h : u^2+v^2 ≤ X i*(2*u)+Y i*(2*v) := by
      nlinarith only [disks i hi,on_circle i hi]
    calc
      _ ≤ w i*(X i*(2*u)+Y i*(2*v)) := mul_le_mul_of_nonneg_left h (weight i hi)
      _ = _ := by ring
  have hsum := Finset.sum_le_sum pointwise
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
    total,meanX,meanY] at hsum
  have zero {a b : ℝ} (h : a^2+b^2≤0) : a=0 := by
    have ha : a*a=0 := by nlinarith only [h,sq_nonneg a,sq_nonneg b]
    rcases mul_eq_zero.mp ha with z | z <;> exact z
  exact ⟨zero (b := v) (by linarith only [hsum]),zero (b := u) (by linarith only [hsum])⟩

theorem pentagon_cosines :
    (3/4:ℝ)<cos (pi/5) ∧ (1/6:ℝ)<cos (2*(pi/5)) ∧
    (5-sqrt 5)/2 < 3/2 := by
  have hs : (2:ℝ)<sqrt 5 := by
    by_contra! bad
    have bound := mul_self_le_mul_self (Real.sqrt_nonneg 5) bad
    nlinarith only [bound,Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
  rw [Real.cos_two_mul,Real.cos_pi_div_five]
  constructor
  · linarith only [hs]
  constructor
  · nlinarith only [hs,Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
  · linarith only [hs]

/-- A pentagon noncorner in all five side-radius disks has small radial
modulus once the corner nearest to the opposite ray has been selected. -/
theorem pentagon_radial_cap {ρ cs : ℝ} (rad : 0≤ρ) (direction : 3/4≤cs)
    (disk : 1+ρ^2+2*ρ*cs ≤ (5-sqrt 5)/2) : ρ<1/3 := by
  have h := mul_nonneg rad (sub_nonneg.mpr direction)
  have bound := pentagon_cosines.2.2
  nlinarith only [disk,h,bound,sq_nonneg ρ]

theorem double_contact_other_corner {ρ cs : ℝ} (rad : 0<ρ) (cap : ρ<1/3)
    (angle : 1/6<cs) : 1+ρ^2-2*ρ*cs<1 := by
  have h : 0 < ρ*(2*cs-ρ) := mul_pos rad (by linarith)
  nlinarith only [h]

/-- Average the third-distance counts from the hull pins and from the
noncorners. Every repeated second-distance contact saves a pin. -/
theorem two_sided_budget {n h u j e : Nat}
    (more_contacts : u<j) (hull_pins : e≤2*h+2*u)
    (noncorner_pins : e+2*h+2*j≤2*n) : e<n := by omega

#print axioms unit_disk_centers
#print axioms pentagon_cosines
#print axioms pentagon_radial_cap
#print axioms double_contact_other_corner
#print axioms two_sided_budget
end Erdos132.CyclicHullContacts
