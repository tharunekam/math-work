import Mathlib

namespace Fleet661

theorem orientation_projective_cross
    {R : Type*} [CommRing R] (i x y z w : R) :
    (x - i*y)*(z+i*w)-(z-i*w)*(x+i*y) =
      2*i*(x*w-y*z) := by
  ring

theorem orientation_det_lagrange (x y z w : ℤ) :
    (x*w-y*z)^2 + (x*z+y*w)^2 =
      (x^2+y^2)*(z^2+w^2) := by
  ring

theorem orientation_det_sq_bound (p x y z w : ℤ)
    (h : (x^2+y^2)*(z^2+w^2) < (2*p)^2) :
    (x*w-y*z)^2 < (2*p)^2 := by
  nlinarith [orientation_det_lagrange x y z w, sq_nonneg (x*z+y*w)]

theorem orientation_even_multiple_zero (p d t k e : ℤ)
    (hp : 0 < p) (hodd : p = 2*k+1)
    (hd : d = p*t) (he : d = 2*e)
    (hl : -(2*p) < d) (hu : d < 2*p) : d = 0 := by
  have hmul : p*t = (2*k+1)*t :=
    congrArg (fun z : ℤ => z*t) hodd
  have ht : t = 2*(e-k*t) := by
    nlinarith [hmul, hd, he]
  have hrep : d = (2*p)*(e-k*t) := calc
    d = p*t := hd
    _ = p*(2*(e-k*t)) := congrArg (fun z : ℤ => p*z) ht
    _ = (2*p)*(e-k*t) := by ring
  by_contra hn
  have hn' : e-k*t ≠ 0 := by
    intro hz
    apply hn
    rw [hrep, hz, mul_zero]
  have hcases : 1 ≤ e-k*t ∨ e-k*t ≤ -1 := by omega
  rcases hcases with hpos | hneg
  · have h := mul_le_mul_of_nonneg_left hpos (show 0 ≤ 2*p by omega)
    nlinarith [h, hrep]
  · have h := mul_le_mul_of_nonneg_left hneg (show 0 ≤ 2*p by omega)
    nlinarith [h, hrep]

theorem orientation_even_det (a b c d : ℤ) :
    a*(2*d)-(2*b)*c = 2*(a*d-b*c) := by ring

theorem orientation_two_switch {F : Type*} [Field F]
    (D r s : F) (hD : D ≠ 0) (hrs : r*s ≠ 1) :
    D*r*s ≠ D := by
  intro he
  have hz : D*(r*s-1)=0 := by linear_combination he
  rcases mul_eq_zero.mp hz with h | h
  · exact hD h
  · exact hrs (sub_eq_zero.mp h)

theorem orientation_combined_budget (total overlap H C alpha beta : ℝ)
    (hH : H ≤ beta*overlap)
    (hC : C ≤ alpha*(total-overlap)) :
    H+C ≤ alpha*total+(beta-alpha)*overlap := by
  linarith

theorem orientation_one_hot_fraction (t : ℝ) (ht : 1 ≤ t) :
    2*(t-1) ≤ 2*t := by linarith

end Fleet661
