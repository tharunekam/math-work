import Mathlib

namespace Fleet661

/-- Two simultaneous center shifts give a four-variable linear equation. -/
theorem two_center_affine_norm_iff {R : Type*} [CommRing R]
    (a b c d u v s t x y z w : R) :
    (a+u*x-v*y+s*z-t*w)^2+(b+v*x+u*y+t*z+s*w)^2 =
      (c+u*x-v*y+s*z-t*w)^2+(d+v*x+u*y+t*z+s*w)^2 ↔
    2*(u*(a-c)+v*(b-d))*x+2*(-v*(a-c)+u*(b-d))*y+
      2*(s*(a-c)+t*(b-d))*z+2*(-t*(a-c)+s*(b-d))*w =
      c^2+d^2-a^2-b^2 := by
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

/-- Cramer's two numerator identities for the rank-two center constraint. -/
theorem two_center_cramer {R : Type*} [CommRing R]
    (a b c d u v x y : R) (h₁ : a*x+b*y=u) (h₂ : c*x+d*y=v) :
    (a*d-b*c)*x=d*u-b*v ∧ (a*d-b*c)*y=a*v-c*u := by
  constructor
  · linear_combination d*h₁-b*h₂
  · linear_combination a*h₂-c*h₁

/-- A rank-two system rigidly determines the relative center. -/
theorem two_center_rank_two_unique {R : Type*} [CommRing R] [IsDomain R]
    (a b c d u v x y x' y' : R) (hd : a*d-b*c≠0)
    (h₁ : a*x+b*y=u) (h₂ : c*x+d*y=v)
    (h₃ : a*x'+b*y'=u) (h₄ : c*x'+d*y'=v) :
    x=x' ∧ y=y' := by
  have hx : (a*d-b*c)*(x-x')=0 := by
    linear_combination d*h₁-d*h₃-b*h₂+b*h₄
  have hy : (a*d-b*c)*(y-y')=0 := by
    linear_combination a*h₂-a*h₄-c*h₁+c*h₃
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hd),
    sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hd)⟩

/-- Cramer's divisibility obstruction over the integers. -/
theorem two_center_rank_two_dvd (a b c d u v x y : ℤ)
    (h₁ : a*x+b*y=u) (h₂ : c*x+d*y=v) :
    (a*d-b*c) ∣ d*u-b*v ∧ (a*d-b*c) ∣ a*v-c*u := by
  obtain ⟨hx, hy⟩ := two_center_cramer a b c d u v x y h₁ h₂
  exact ⟨⟨x, hx.symm⟩, ⟨y, hy.symm⟩⟩

/-- A common divisor of all four row coefficients must divide the target. -/
theorem two_center_four_coefficient_dvd (a b c d g x y z w t : ℤ)
    (ha : g ∣ a) (hb : g ∣ b) (hc : g ∣ c) (hd : g ∣ d)
    (h : a*x+b*y+c*z+d*w=t) : g ∣ t := by
  obtain ⟨a', ha'⟩ := ha
  obtain ⟨b', hb'⟩ := hb
  obtain ⟨c', hc'⟩ := hc
  obtain ⟨d', hd'⟩ := hd
  refine ⟨a'*x+b'*y+c'*z+d'*w, ?_⟩
  linear_combination -h+x*ha'+y*hb'+z*hc'+w*hd'

end Fleet661
