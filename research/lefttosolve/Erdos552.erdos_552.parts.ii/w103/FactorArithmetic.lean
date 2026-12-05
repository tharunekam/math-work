import Std

namespace Erdos552.FactorArithmetic

/-- Integral version of the incidence quadratic. With p² ≥ s the edge
count between the two sets is at most s + t*p. -/
theorem cutEdgeBound (e s t p : Int) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hp : 0 ≤ p) (hsp : s ≤ p*p)
    (hcodegree : e*e ≤ s*(e+t*(t-1))) :
    e ≤ s + t*p := by
  by_cases ok : e ≤ s + t*p
  · exact ok
  · exfalso
    have high : s + t*p < e := by omega
    have htp := Int.mul_nonneg ht hp
    have ht2 := Int.mul_nonneg ht ht
    have h1 := Int.mul_nonneg (show 0 ≤ e-s-t*p-1 by omega)
      (show 0 ≤ e+t*p by omega)
    have h2 := Int.mul_nonneg ht2 (show 0 ≤ p*p-s by omega)
    have h3 := Int.mul_nonneg hs ht
    have h4 := Int.mul_nonneg hs htp
    grind

/-- The small-cut estimates bound the number of components by 4h/d.
x is the union size of every component except the largest. -/
theorem smallCut (h x q d : Int) (hd : 1 ≤ d) (hx : 1 ≤ x)
    (hq : q ≤ 1+x) (hbound : d*x ≤ 2*h) :
    d*q ≤ 4*h := by
  have h1 := Int.mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ x-1 by omega)
  have h2 := Int.mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ 1+x-q by omega)
  grind

/-- Sufficient numerical conditions for the deficiency in Tutte's f-factor
theorem. q is the odd-component count. The conditional hypothesis bounds
the square root of s only in the small-S case, where this bound is needed. -/
theorem tutteCut (s t e q d b p fS fT residualDegree : Int)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hcomponents : 2*q ≤ s+t)
    (hS : s ≤ fS) (hT : fT ≤ b*t)
    (hres : 0 ≤ residualDegree) (hdegree : d*t-e ≤ residualDegree)
    (hcodegree : e*e ≤ s*(e+t*(t-1)))
    (hsmall : s < (2*b+1)*t → 0 ≤ p ∧ s ≤ p*p ∧ p+4*b+2 ≤ d) :
    0 ≤ fS + residualDegree - fT - q := by
  by_cases big : (2*b+1)*t ≤ s
  · grind
  · have hlt : s < (2*b+1)*t := by omega
    obtain ⟨hp, hsp, hpd⟩ := hsmall hlt
    have he := cutEdgeBound e s t p hs ht hp hsp hcodegree
    have margin := Int.mul_nonneg (show 0 ≤ d-p-4*b-2 by omega) ht
    grind

#print axioms cutEdgeBound
#print axioms smallCut
#print axioms tutteCut

end Erdos552.FactorArithmetic
