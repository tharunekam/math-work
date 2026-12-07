module
prelude
public import Init.ByCases
public import Init.Data.Int.Order
public import Init.Grind
public import Init.GrindInstances.Ring.Int
public import Init.Grind.Ordered.Int
public import Init.Omega

@[expose] public section
namespace IntegerQuadratic
/-- Both endpoints are included, so ties between adjacent integers are allowed. -/
theorem nearest (s w j d : Int) (hs : 0 < s)
    (lower : (2*j-1)*s ≤ w) (upper : w ≤ (2*j+1)*s) :
    w*d-s*d*d ≤ w*j-s*j*j := by
  have hs0 : 0 ≤ s := by omega
  by_cases hd : d = j
  · subst d
    omega
  by_cases hlt : d < j
  · have separated : 0 ≤ j-d-1 := by omega
    have bound := Int.mul_nonneg separated hs0
    have eq : w-(d+j)*s = (w-(2*j-1)*s)+(j-d-1)*s := by grind
    have sign : 0 ≤ w-(d+j)*s := by omega
    have hdiff : 0 ≤ j-d := by omega
    have hprod := Int.mul_nonneg hdiff sign
    have fact : w*j-s*j*j-(w*d-s*d*d) = (j-d)*(w-(d+j)*s) := by grind
    omega
  · have separated : 0 ≤ d-j-1 := by omega
    have bound := Int.mul_nonneg separated hs0
    have eq : (d+j)*s-w = ((2*j+1)*s-w)+(d-j-1)*s := by grind
    have sign : 0 ≤ (d+j)*s-w := by omega
    have hdiff : 0 ≤ d-j := by omega
    have hprod := Int.mul_nonneg hdiff sign
    have fact : w*j-s*j*j-(w*d-s*d*d) = (d-j)*((d+j)*s-w) := by grind
    omega


/-- The rounding at a half-integer tie may select the higher of the two maximizers. -/
theorem nearest10000 (w d : Int) :
    w*d-10000*d*d ≤ w*((w+10000)/20000)-
      10000*((w+10000)/20000)*((w+10000)/20000) := by
  apply nearest
  · decide
  · omega
  · omega

/-- One comparison at the center proves the bound at every integer. -/
theorem charge_from_center (w charge : Int)
    (check : w*((w+10000)/20000)-
      10000*((w+10000)/20000)*((w+10000)/20000) ≤ charge) (d : Int) :
    w*d-10000*d*d ≤ charge :=
  Int.le_trans (nearest10000 w d) check

#print axioms nearest
#print axioms nearest10000
#print axioms charge_from_center
end IntegerQuadratic
