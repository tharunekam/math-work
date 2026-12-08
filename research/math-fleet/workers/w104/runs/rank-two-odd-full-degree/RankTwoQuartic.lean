import Mathlib
namespace MathFleet.W104.RankTwoQuartic

-- Algebraic core of the independent rank-two contradiction. Candidate; not compiled.
theorem quartic {F : Type*} [Field F] (x u a b c : F)
    (htwo : (2 : F) = 0) (hxu : x * u = 1)
    (hb : b * b = b) (hc : c * c = c)
    (hf : a + u = (x + b*u + c + b)^2 + a*(x+b*u+c+b)+c) :
    x^4 + a*x^3 + (b+a*(c+b+1))*x^2 + (a*b+1)*x + b = 0 := by
  linear_combination (-x^2) * hf +
    (-a*b*x-b^2*u*x-2*b^2*x-b^2-2*b*c*x-2*b*x^2+x) * hxu +
    (-x^2-2*x-1) * hb + (-x^2) * hc +
    (a*x^2-b*c*x^2-b*c*x-b*x^3-b*x^2-b*x-c*x^3-c*x^2+x) * htwo

#print axioms quartic
end MathFleet.W104.RankTwoQuartic
