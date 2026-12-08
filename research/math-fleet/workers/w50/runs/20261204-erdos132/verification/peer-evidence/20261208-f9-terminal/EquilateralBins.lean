import Mathlib

namespace Erdos132.EquilateralBins

/-- Equidistance in the cyclic bin forces concentricity or a common displacement.
The three offsets are twice a vector and twice its two rotations by 120 degrees. -/
theorem cyclic_bin_rigidity (x y u v r : ℝ) (hr : r^2 = 3)
    (h₁ : (2*x+2*u)^2 + (2*y+2*v)^2 =
      (2*x-u-r*v)^2 + (2*y+r*u-v)^2)
    (h₂ : (2*x+2*u)^2 + (2*y+2*v)^2 =
      (2*x-u+r*v)^2 + (2*y-r*u-v)^2) :
    (x = 0 ∧ y = 0) ∨ (u = 0 ∧ v = 0) := by
  have hd : x*u + y*v = 0 := by
    linear_combination (1/24 : ℝ)*h₁ + (1/24 : ℝ)*h₂ + ((u^2+v^2)/12)*hr
  have hc' : r*(x*v-y*u) = 0 := by
    linear_combination (1/8 : ℝ)*h₁ - (1/8 : ℝ)*h₂
  have hr0 : r ≠ 0 := by
    intro h
    rw [h] at hr
    norm_num at hr
  have hc := (mul_eq_zero.mp hc').resolve_left hr0
  have hz : (x^2+y^2)*(u^2+v^2) = 0 := by
    linear_combination (x*u+y*v)*hd + (x*v-y*u)*hc
  have bothZero (a b : ℝ) (h : a^2+b^2 = 0) : a = 0 ∧ b = 0 := by
    constructor
    · have hm : a*a = 0 := by nlinarith [sq_nonneg b, sq_nonneg a]
      rcases mul_eq_zero.mp hm with ha | ha <;> exact ha
    · have hm : b*b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      rcases mul_eq_zero.mp hm with hb | hb <;> exact hb
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl (bothZero x y h)
  · exact Or.inr (bothZero u v h)

/-- A circle cuts an affine line in at most two points, in the scalar
quadratic form needed for an anticyclic bin. -/
theorem anticyclic_bin_collision (a b s t u : ℝ) (ha : a ≠ 0)
    (hst : a*s^2+b*s = a*t^2+b*t)
    (htu : a*t^2+b*t = a*u^2+b*u) : s=t ∨ t=u ∨ s=u := by
  by_cases hst' : s=t
  · exact Or.inl hst'
  by_cases htu' : t=u
  · exact Or.inr (Or.inl htu')
  have h₁ : (s-t)*(a*(s+t)+b)=0 := by linear_combination hst
  have h₂ : (t-u)*(a*(t+u)+b)=0 := by linear_combination htu
  have h₁' := (mul_eq_zero.mp h₁).resolve_left (sub_ne_zero.mpr hst')
  have h₂' := (mul_eq_zero.mp h₂).resolve_left (sub_ne_zero.mpr htu')
  have h₃ : a*(s-u)=0 := by linear_combination h₁' - h₂'
  exact Or.inr (Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp h₃).resolve_left ha)))

/-- A chord between two sites on the same circle has an exact projective
direction, in a denominator-free form that also holds for a zero chord. -/
theorem chord_direction_mul (x y : ℂ) (h : x * star x = y * star y) :
    (x-y) * star y = -x * (star x - star y) := by
  linear_combination h

#print axioms chord_direction_mul
#print axioms cyclic_bin_rigidity
#print axioms anticyclic_bin_collision
end Erdos132.EquilateralBins
