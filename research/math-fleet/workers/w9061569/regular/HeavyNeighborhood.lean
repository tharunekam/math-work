import Mathlib

namespace Erdos552

/-- Exact surplus ledger after splitting off the fully low-degree neighborhood. -/
theorem heavy_neighborhood_ledger
    (F t b I H R x Y m c defect e ell K : ℤ)
    (hY : Y = t*m-K+ell)
    (hmom : 2*e = F+2*t*I*H-H^2+(2*t-2*b)*x-R+
      b*(b+1)*(c-I)-2*(t-b)*Y+(t*(t+1)-b*(b+1))*m-defect) :
    2*e+defect+2*(t-b)*(R-x+ell) =
      F+2*t*I*H-H^2+(2*t-2*b-1)*R+b*(b+1)*(c-I)-
      (t-b)*(t-b-1)*m+2*(t-b)*K := by
  rw [hmom, hY]
  ring

/-- The ordinary heavy vertex still gives the larger corrected upper bound. -/
theorem heavy_neighborhood_compare (q t b c S F s : ℤ)
    (ht : 0 ≤ t) (hb : b ≤ t) :
    F+2*t*q-q^2+(2*t-2*b-1)*(S-q)+b*(b+1)*(c-1)-
      (t-b)*(t-b-1)*q+2*(t-b)*(t^2+1-s) ≤
    F-(q-t)^2+(2*t-2*b-1)*(S-q+t)+b*(b+1)*c-
      (t-b)*(t-b-1)*(q+1)+2*(t-b)*(t^2+t+1-s) := by
  have h := mul_nonneg ht (sub_nonneg.mpr hb)
  nlinarith only [h]

private def splitUpper (q t s b : ℤ) : ℤ :=
  let n := q*q+q+1-t
  let c := (t+1)*(q-t)+s
  let S := (q+t+1)*c-(t+1)*n
  let F := c*(c-1)-(2*t+1)*S-t*(t+1)*(n-c)-t*(n-2*c)
  F-(q-t)^2+(2*t-2*b-1)*(S-q+t)+b*(b+1)*c-
    (t-b)*(t-b-1)*(q+1)+2*(t-b)*(t^2+t+1-s)

private def splitCoeff (t s b : ℤ) : ℤ :=
  t*(t+1)+t*(t-b)^2+(2*(s-1)-2*t^2-3*t)*(t-b)

/-- The corrected upper bound is affine in q with this exact coefficient. -/
theorem heavy_neighborhood_coefficient (q t s b : ℤ) :
    splitUpper q t s b = splitUpper 0 t s b + splitCoeff t s b*q := by
  unfold splitUpper splitCoeff
  ring

/-- At even square shifts the strict improvement is an exact linear gap. -/
theorem heavy_neighborhood_square_gap (m j : ℤ) :
    splitCoeff ((2*m)^2)
      ((2*m)^4+6*m^2-((2*m)^2+1)*(2*m)+2*j+1)
      ((2*m)^2-2*m) = (2*m)*(4*j-2*m) := by
  unfold splitCoeff
  ring

end Erdos552

#print axioms Erdos552.heavy_neighborhood_ledger
#print axioms Erdos552.heavy_neighborhood_compare
#print axioms Erdos552.heavy_neighborhood_coefficient
#print axioms Erdos552.heavy_neighborhood_square_gap
