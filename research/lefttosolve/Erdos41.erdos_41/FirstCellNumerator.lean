module
prelude
public import RmsFirstCell

@[expose] public section
namespace Erdos41.FirstCellNumerator

def alpha3 (a b : Nat) := a*b^4+a^2*b^3+a^3*b^2
def alpha5 (a b : Nat) := alpha3 a b+a^4*b+a^5

def numerator (a b x y : Nat) :=
  (30*a*b^4*(x+y)^2+5*alpha3 a b*x*(x+y)) - 3*alpha5 a b*x^2

def denominator (b x y : Nat) := 30*b^5*(x+y)^2

/-- Squared finite-cell target against its exact angular denominator.
Here x/(x+y)=t^2, a/b is the geometric step. -/
theorem certified (a b x y : Nat) (ab : a≤b) :
    (x^2+x*y+y^2)*(numerator a b x y)^2≤(x+y)^2*(denominator b x y)^2 := by
  let m := x*y
  let n := (x+y)^2
  let c := x^2+x*y+y^2
  let positive := 30*a*b^4*n+5*alpha3 a b*x*(x+y)
  let negative := 3*alpha5 a b*x^2
  let w := 15*b^5
  have test := RmsFirstCell.cell a b x (x+y) ab (by omega)
  change positive+w*x^2≤30*b^5*n+w*x*(x+y)+negative at test
  have reorg : 30*b^5*n+w*x*(x+y) = w*(2*n+m)+w*x^2 := by
    dsimp only [n,m,w]
    grind
  rw [reorg] at test
  have bound : numerator a b x y≤w*(2*n+m) := by
    change positive-negative≤w*(2*n+m)
    omega
  have geom : m+c=n := by dsimp only [m,c,n]; grind
  have kernel := RmsFirstCell.kernel m c
  rw [geom] at kernel
  change c*(numerator a b x y)^2≤n*(denominator b x y)^2
  calc
    _ ≤ c*(w*(2*n+m))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound 2)
    _ = w^2*(c*(2*n+m)^2) := by grind
    _ ≤ w^2*(4*n^3) := Nat.mul_le_mul_left _ kernel
    _ = n*(denominator b x y)^2 := by dsimp only [n,w,denominator]; grind

/-- The physical rank denominator factors into the angular denominator
and the sum of the two squared rank coordinates. -/
theorem factor (x y : Nat) :
    (x^2+x*y+y^2)*(x+(x+y))=x^3+(x+y)^3 := by grind

end Erdos41.FirstCellNumerator
#print axioms Erdos41.FirstCellNumerator.certified
#print axioms Erdos41.FirstCellNumerator.factor
