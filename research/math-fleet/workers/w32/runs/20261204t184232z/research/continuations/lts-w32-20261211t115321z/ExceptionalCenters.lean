import Mathlib

namespace Fleet661

/-- Two elements with fixed sum and product are the roots of the same quadratic. -/
theorem centered_reflection_factor {R : Type*} [CommRing R]
    (a b c d : R) (hs : a+b=c+d) (hp : a*b=c*d) :
    (a-c)*(a-d)=0 := by
  linear_combination a*hs-hp

/-- The domain argument gives one global reflection alternative. -/
theorem centered_reflection_alternative {R : Type*} [CommRing R] [IsDomain R]
    (a b c d : R) (hs : a+b=c+d) (hp : a*b=c*d) : a=c ∨ a=d := by
  rcases mul_eq_zero.mp (centered_reflection_factor a b c d hs hp) with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

/-- One nonzero component and the mixed product force the other. -/
theorem centered_mixed_component {R : Type*} [CommRing R] [IsDomain R]
    (a b c : R) (ha : a≠0) (h : a*b=a*c) : b=c := by
  have hh : a*(b-c)=0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left ha)

/-- Unequal homogeneous degrees are separated except at resonance. -/
theorem centered_nonresonance (a b : ℕ) (ha : 0<a) (hb : a<b)
    (h : b≠2*a) : a<2*a ∧ a<b ∧ 2*a≠b ∧
      2*a<a+b ∧ b<a+b ∧ a+b<2*b := by
  omega

/-- A common displacement translation linearizes the difference of squared norms. -/
theorem exceptional_center_shift {R : Type*} [CommRing R]
    (a b c d x y : R) :
    ((a+x)^2+(b+y)^2)-((c+x)^2+(d+y)^2)=
      a^2+b^2-c^2-d^2+2*(x*(a-c)+y*(b-d)) := by
  ring

/-- Exact lattice equation for a Gaussian-multiple translation. -/
theorem exceptional_gaussian_shift_iff {R : Type*} [CommRing R]
    (a b c d u v x y : R) :
    (a+u*x-v*y)^2+(b+v*x+u*y)^2=(c+u*x-v*y)^2+(d+v*x+u*y)^2 ↔
      2*(u*(a-c)+v*(b-d))*x+2*(-v*(a-c)+u*(b-d))*y=c^2+d^2-a^2-b^2 := by
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

/-- A common divisor of the two linear coefficients divides the target. -/
theorem exceptional_shift_divisor (a b c g x y : ℤ)
    (ha : g ∣ a) (hb : g ∣ b) (h : a*x+b*y=c) : g ∣ c := by
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hb
  refine ⟨s*x+t*y, ?_⟩
  linear_combination -h+x*hs+y*ht

/-- Norm comparison of a complex profile and its conjugate with fixed affine origin. -/
theorem exceptional_complement_reflection {R : Type*} [CommRing R]
    (a b u v x y : R) :
    ((a+u*x-v*y)^2+(b+v*x+u*y)^2)-
      ((a+u*x+v*y)^2+(b+v*x-u*y)^2)=4*y*(u*b-v*a) := by
  ring

/-- The inside/outside split-component equations force the excluded residue. -/
theorem exceptional_complement_residue {R : Type*} [CommRing R]
    (d e l : R) (h1 : l=2*d+1-e) (h2 : l=d+1) : e=d := by
  linear_combination h1-h2

end Fleet661
