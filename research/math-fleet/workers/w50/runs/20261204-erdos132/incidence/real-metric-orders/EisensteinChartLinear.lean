import Mathlib

namespace Erdos132.EisensteinChartLinear

def normForm {R : Type*} [CommRing R] (x y : R) : R := x^2 + x*y + y^2

def differential {R : Type*} [CommRing R] (x y u v : R) : R :=
  (2*x+y)*u + (x+2*y)*v

/-- The expansion is valid over arbitrary ramification and in arbitrary characteristic. -/
theorem lift {R : Type*} [CommRing R] (x y u v t : R) :
    normForm (x+t*u) (y+t*v) =
      normForm x y + t*differential x y u v + t^2*normForm u v := by
  unfold normForm differential
  ring

theorem unit_row (x y u v carry : ℤ) (base : normForm x y = 1+5*carry)
    (unit : (25:ℤ) ∣ normForm (x+5*u) (y+5*v)-1) :
    (5:ℤ) ∣ carry+differential x y u v := by
  obtain ⟨w,hw⟩ := unit
  rw [lift,base] at hw
  exact ⟨w-normForm u v,by linarith only [hw]⟩

/-- Two edges of any other singleton bank eliminate its unknown true length. -/
theorem equal_bank_row (x y u v X Y U V carry : ℤ)
    (base : normForm x y - normForm X Y = 5*carry)
    (eqmod : (25:ℤ) ∣ normForm (x+5*u) (y+5*v) - normForm (X+5*U) (Y+5*V)) :
    (5:ℤ) ∣ carry+differential x y u v-differential X Y U V := by
  obtain ⟨w,hw⟩ := eqmod
  rw [lift,lift] at hw
  exact ⟨w-normForm u v+normForm U V,by linarith only [hw,base]⟩

theorem first_motion {R : Type*} [CommRing R] (x y u v t : R) (ht : t^2=0) :
    normForm (x+t*u) (y+t*v) = normForm x y + t*differential x y u v := by
  rw [lift,ht,zero_mul,add_zero]

/-- Equal rows have the same derivative modulo the annihilator of the scale. -/
theorem tangent_row {R : Type*} [CommRing R] (x y u v X Y U V t : R)
    (ht : t^2=0) (base : normForm x y = normForm X Y)
    (actual : normForm (x+t*u) (y+t*v) = normForm (X+t*U) (Y+t*V)) :
    t*(differential x y u v-differential X Y U V) = 0 := by
  rw [first_motion x y u v t ht,first_motion X Y U V t ht,base] at actual
  rw [mul_sub,sub_eq_zero]
  exact add_left_cancel actual

/-- For integral coordinates a unit difference has inverse its conjugate. -/
theorem anchor_normalization {R : Type*} [CommRing R] (x y a b : R) :
    normForm (x*(a+b)+y*b) (-x*b+y*a) = normForm x y * normForm a b := by
  unfold normForm
  ring

#print axioms unit_row
#print axioms equal_bank_row
#print axioms tangent_row
#print axioms anchor_normalization

end Erdos132.EisensteinChartLinear
