module
prelude
public import Init.GrindInstances.Ring.Int
public import Init.Grind
public import Init.Omega
@[expose] public section
namespace Erdos41.CubicPolynomialCollision

def value (a b c d z : Int) : Int := a*z^3 + b*z^2 + c*z + d

/-- A six-index identity valid for every integral cubic, including both its
quadratic and linear coefficients. No positivity assumptions enter this identity. -/
theorem polynomial_identity (a b c d k n : Int) :
    let S := b-1+3*a*k
    let x := S+2+12*a*n
    let w := 3*a+2*S+k+2*(S+2)*n+12*a*n^2
    let u := w-6*a-3*S
    value a b c d (u+x) + value a b c d (u-x) + value a b c d w =
      value a b c d (u+x+2*S) + value a b c d (u-x+2*S) + value a b c d (w-4*S) := by
  dsimp only [value]
  grind

end Erdos41.CubicPolynomialCollision
#print axioms Erdos41.CubicPolynomialCollision.polynomial_identity
