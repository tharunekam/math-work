import RelativeDerivative

namespace MathFleet.W104.CubicNorm
open Lean.Grind
variable {R : Type} [CommRing R] [IsCharP R 2]

def normPolynomial (p r c z : R) := z^3+p*z^2+r*z+c

theorem difference_factor (p r c t w : R) :
    w*normPolynomial p r c t+t*normPolynomial p r c w
    =(t+w)*((t*w)*(t+w+p)+c) := by
  unfold normPolynomial
  grind

theorem numerator_reduction (p r c t w : R) :
    w*normPolynomial p r c t
    = (t*w)^2+r*(t*w)+c*(t+w)+t*((t*w)*(t+w+p)+c) := by
  unfold normPolynomial
  grind

theorem quintic_elimination {S P p r c : R} (hp : P*(S+p)=c)
    (he : S^3+c*S=P^2+r*P) :
    (S^3+c*S)*(S+p)^2+r*c*(S+p)+c^2=0 := by
  rw [he,←hp]
  grind

#print axioms difference_factor
#print axioms numerator_reduction
#print axioms quintic_elimination
end MathFleet.W104.CubicNorm
