import Init.Data.Rat.Lemmas

namespace SadowskiRealGap

/-- Positive lower bound for the first nonconstant Laurent coefficient, after
clearing the fixed positive factors. Here w=n² and k is the slope of the mark. -/
theorem linear_coefficient (w k : Rat) (hw : 9 ≤ w) (hk : k ≤ 20) :
    50*k ≤ (120-k)*(w+1) := by
  have h : 0≤(20-k)*(w+1) := Rat.mul_nonneg (by grind) (by grind)
  grind

/-- Three times the residual has to be an integer for two integral abscissas. -/
theorem integer_gap (n x y : Int) :
    let z := 3*(n*n*y-x)+(n*n-1)
    ¬(0<z ∧ z<1) ∧ ¬(-1<z ∧ z<0) := by dsimp only; omega

/-- First two nonzero coefficients of the inverse elliptic logarithm are fixed
by the short Weierstrass differential equation. The leading term is l^(-2). -/
theorem first_laurent_coefficients (a b h k : Rat)
    (fourth : -2*h=3*h+a) (sixth : -4*k=3*k+b) :
    5*h = -a ∧ 7*k = -b := by grind

#print axioms linear_coefficient
#print axioms integer_gap
#print axioms first_laurent_coefficients
end SadowskiRealGap
