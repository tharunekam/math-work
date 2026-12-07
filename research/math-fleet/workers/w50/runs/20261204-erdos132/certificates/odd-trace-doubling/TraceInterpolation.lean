import TraceDoubling

namespace Erdos132.TraceInterpolation

open TraceDoubling
open scoped Classical

variable {F : Type*} [Field F]

/-- Two affine matches with field-valued abscissae and ordinates
recover the originally arbitrary ambient coefficients. -/
theorem affine_coefficients (K : Subfield F) {a b x y : F} (kx : x∈K) (ky : y∈K)
    (xy : x≠y) (fx : a*x+b∈K) (fy : a*y+b∈K) : a∈K ∧ b∈K := by
  have eq : a=((a*x+b)-(a*y+b))/(x-y) := by
    apply (eq_div_iff_mul_eq (sub_ne_zero.mpr xy)).mpr
    ring
  have ak : a∈K := by
    rw [eq]
    exact K.div_mem (K.sub_mem fx fy) (K.sub_mem kx ky)
  have back : b=(a*x+b)-a*x := by ring
  refine ⟨ak,?_⟩
  rw [back]
  exact K.sub_mem fx (K.mul_mem ak kx)

variable [CharZero F]

/-- Interpolating x times each known spoke gives a quadratic with
three distinct known abscissae and ordinates. -/
theorem quadratic_coefficients (K : Subfield F) {a b c x y z : F}
    (kx : x∈K) (ky : y∈K) (kz : z∈K) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (fx : a*x^2+b*x+c∈K) (fy : a*y^2+b*y+c∈K) (fz : a*z^2+b*z+c∈K) :
    a∈K ∧ b∈K ∧ c∈K := by
  have slope {u v : F} (hu : u∈K) (hv : v∈K) (ne : u≠v)
      (fu : a*u^2+b*u+c∈K) (fv : a*v^2+b*v+c∈K) : a*(u+v)+b∈K := by
    have eq : a*(u+v)+b=((a*u^2+b*u+c)-(a*v^2+b*v+c))/(u-v) := by
      apply (eq_div_iff_mul_eq (sub_ne_zero.mpr ne)).mpr
      ring
    rw [eq]
    exact K.div_mem (K.sub_mem fu fv) (K.sub_mem hu hv)
  have sx := slope kx ky xy fx fy
  have sz := slope kx kz xz fx fz
  have diff : x+y≠x+z := fun eq => yz (add_left_cancel eq)
  obtain ⟨ka,kb⟩ := affine_coefficients K (K.add_mem kx ky) (K.add_mem kx kz) diff sx sz
  refine ⟨ka,kb,?_⟩
  have eq : c=(a*x^2+b*x+c)-(a*x^2+b*x) := by ring
  rw [eq]
  exact K.sub_mem fx (K.add_mem (K.mul_mem ka (K.pow_mem kx 2)) (K.mul_mem kb kx))

theorem spoke_coefficients (K : Subfield F) {a b c x y z : F}
    (kx : x∈K) (ky : y∈K) (kz : z∈K) (xn : x≠0) (yn : y≠0) (zn : z≠0)
    (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (fx : spoke a b c x∈K) (fy : spoke a b c y∈K) (fz : spoke a b c z∈K) :
    a∈K ∧ b∈K ∧ c∈K := by
  have row {u : F} (ku : u∈K) (un : u≠0) (h : spoke a b c u∈K) :
      b*u^2+a*u+c∈K := by
    have eq : b*u^2+a*u+c=u*spoke a b c u := by
      dsimp [spoke]
      field_simp [un]
      ring
    rw [eq]
    exact K.mul_mem ku h
  obtain ⟨kb,ka,kc⟩ := quadratic_coefficients K kx ky kz xy xz yz (row kx xn fx)
    (row ky yn fy) (row kz zn fz)
  exact ⟨ka,kb,kc⟩

#print axioms affine_coefficients
#print axioms quadratic_coefficients
#print axioms spoke_coefficients

end Erdos132.TraceInterpolation
