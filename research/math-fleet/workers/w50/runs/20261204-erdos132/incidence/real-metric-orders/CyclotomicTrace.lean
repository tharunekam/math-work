import Mathlib

namespace Erdos132.CyclotomicTrace

theorem ninth {K : Type*} [Field K] {x : K} (h₉ : x^9 = 1) (h₃ : x^3 ≠ 1) :
    (x+x⁻¹)^3 - 3*(x+x⁻¹) + 1 = 0 := by
  have nx : x ≠ 0 := by intro z; simp [z] at h₉
  have prod : (x^3-1)*(x^6+x^3+1)=0 := by linear_combination h₉
  have phi := (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr h₃)
  have lifted : x^3*((x+x⁻¹)^3-3*(x+x⁻¹)+1)=0 := by
    calc
      _ = x^6+x^3+1 := by field_simp [nx] <;> ring
      _ = 0 := phi
  exact (mul_eq_zero.mp lifted).resolve_left (pow_ne_zero _ nx)

theorem fifteenth {K : Type*} [Field K] {x : K} (h₁₅ : x^15 = 1)
    (h₃ : x^3 ≠ 1) (h₅ : x^5 ≠ 1) :
    (x+x⁻¹)^4 - (x+x⁻¹)^3 - 4*(x+x⁻¹)^2 + 4*(x+x⁻¹) + 1 = 0 := by
  have nx : x ≠ 0 := by intro z; simp [z] at h₁₅
  let f := x^8-x^7+x^5-x^4+x^3-x+1
  have prod : ((x^3-1)*(x^5-1))*f=0 := by
    dsimp [f]
    calc
      _ = (x^15-1)*(x-1) := by ring
      _ = 0 := by rw [h₁₅, sub_self, zero_mul]
  have phi := (mul_eq_zero.mp prod).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr h₃) (sub_ne_zero.mpr h₅))
  have lifted : x^4*((x+x⁻¹)^4-(x+x⁻¹)^3-4*(x+x⁻¹)^2+4*(x+x⁻¹)+1)=0 := by
    calc
      _ = f := by dsimp [f]; field_simp [nx] <;> ring
      _ = 0 := phi
  exact (mul_eq_zero.mp lifted).resolve_left (pow_ne_zero _ nx)

theorem fifth_quotient_is_dyadic {A : Type*} [CommRing A]
    (h : (-1 : A)^5 = 1) : (2 : A) = 0 := by
  have e : (-1 : A) = 1 := by
    calc
      (-1 : A) = (-1 : A)^5 := by ring
      _ = 1 := h
  linear_combination -e

#print axioms ninth
#print axioms fifteenth
#print axioms fifth_quotient_is_dyadic

end Erdos132.CyclotomicTrace
