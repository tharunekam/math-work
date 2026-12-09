import Mathlib.Tactic

namespace BealFiveThree
namespace FreyAtTwoModel

def affine {R : Type*} [CommRing R] (x y u w : R) : R :=
  w^2 + (u^3+x)*w - (2*x*u^3 + 3*y*u + x^2)

def reverseChart {R : Type*} [CommRing R] (x y v z : R) : R :=
  z^2 + (1+x*v^3)*z - (2*x*v^3 + 3*y*v^5 + x^2*v^6)

/-- Integral completing-the-square identity. It also holds at residue characteristic two. -/
theorem integral_change {R : Type*} [CommRing R] (x y u w : R) :
    (2*w+u^3+x)^2 - (u^6+10*x*u^3+12*y*u+5*x^2) = 4*affine x y u w := by
  unfold affine
  ring

/-- The infinity chart obtained by the weight-three coordinate change. -/
theorem reciprocal_chart {K : Type*} [Field K] (x y v w : K) (hv : v ≠ 0) :
    v^6 * affine x y v⁻¹ w = reverseChart x y v (v^3 * w) := by
  field_simp [affine, reverseChart, hv]
  ring

def partialU {R : Type*} [CommRing R] (x y u w : R) : R :=
  3*u^2*w - 6*x*u^2 - 3*y

def partialW {R : Type*} [CommRing R] (x u w : R) : R := 2*w+u^3+x

/-- Explicit first-order expansion identifies both partial derivatives over arbitrary base rings. -/
theorem tangent_expansion {R : Type*} [CommRing R] (x y u w a b t : R) :
    affine x y (u+t*a) (w+t*b) =
      affine x y u w + t*(partialU x y u w * a + partialW x u w * b) +
      t^2*(b^2+3*u^2*a*b+3*u*a^2*w+t*(3*u*a^2*b+a^3*w)+t^2*a^3*b
            -6*x*u*a^2-2*x*t*a^3) := by
  unfold affine partialU partialW
  ring

theorem reverse_vertical_expansion {R : Type*} [CommRing R] (x y v z t : R) :
    reverseChart x y v (z+t) =
      reverseChart x y v z + t*(2*z+1+x*v^3) + t^2 := by
  unfold reverseChart
  ring

section ResidueTwo
variable {K : Type*} [Field K] [CharP K 2]

theorem fibre_equations (u w : K) :
    affine 1 0 u w = w^2+(u^3+1)*w-1 ∧
    affine 0 1 u w = w^2+u^3*w-u := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  unfold affine
  constructor
  · linear_combination -(u^3)*h2
  · linear_combination -u*h2

theorem even_Y_regular (u w : K) (point : affine 1 0 u w = 0) :
    partialU 1 0 u w ≠ 0 ∨ partialW 1 u w ≠ 0 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have h3 : (3 : K) = 1 := by linear_combination h2
  have h6 : (6 : K) = 0 := by linear_combination 3*h2
  by_contra! bad
  have du : u^2*w = 0 := by simpa [partialU, h3, h6] using bad.1
  have dw : u^3+1 = 0 := by simpa [partialW, h2] using bad.2
  rcases mul_eq_zero.mp du with hu | hw
  · have u0 : u = 0 := by
      by_contra hn
      exact (pow_ne_zero 2 hn) hu
    simp [u0] at dw
  · rw [(fibre_equations u w).1, hw] at point
    simp at point

theorem even_X_regular (u w : K) :
    partialU 0 1 u w ≠ 0 ∨ partialW 0 u w ≠ 0 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have h3 : (3 : K) = 1 := by linear_combination h2
  by_contra! bad
  have van : u^3 = 0 := by simpa [partialW, h2] using bad.2
  have u0 : u = 0 := by
    by_contra hn
    exact (pow_ne_zero 3 hn) van
  have du := bad.1
  simp [partialU, u0, h3] at du

/-- Both points over infinity are rational over the ground field and geometrically regular. -/
theorem infinity_fibre (x y z : K) :
    (reverseChart x y 0 z = 0 ↔ z=0 ∨ z=1) ∧ (2*z+1+x*(0:K)^3) ≠ 0 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  constructor
  · have identity : reverseChart x y 0 z = z*(z+1) := by
      simp [reverseChart]
      ring
    rw [identity, mul_eq_zero]
    constructor
    · rintro (hz | hz)
      · exact Or.inl hz
      · exact Or.inr (by linear_combination hz - h2)
    · rintro (hz | hz)
      · exact Or.inl hz
      · exact Or.inr (by linear_combination hz + h2)
  · simp [h2]

#print axioms fibre_equations
#print axioms even_Y_regular
#print axioms even_X_regular
#print axioms infinity_fibre
end ResidueTwo

#print axioms integral_change
#print axioms reciprocal_chart
#print axioms tangent_expansion
#print axioms reverse_vertical_expansion
end FreyAtTwoModel
end BealFiveThree
