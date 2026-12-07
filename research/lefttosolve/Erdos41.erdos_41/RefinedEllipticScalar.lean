module
prelude
public import RmsEllipticScalar

@[expose] public section
namespace Erdos41.RefinedEllipticScalar
open RmsEllipticScalar

def accuracy : Nat → Nat
  | 0 => 2
  | j+1 => (2*accuracy j-1)^2

def radius : Nat := 2^60
def kept : Nat := radius-3

theorem five : accuracy 5=786292024016459316676609 := by decide +kernel

theorem rounding : accuracy 5*kept^2≤(accuracy 5-1)*(radius-2)^2 := by decide +kernel

def result : Fraction :=
  mul (lower (2^30) (2^70) 30 (kept+1) 15) ⟨(kept+1)^2,radius^2⟩

theorem separation : beats result 1550186556306248 1000000000000000 := by decide +kernel

end Erdos41.RefinedEllipticScalar
#print axioms Erdos41.RefinedEllipticScalar.five
#print axioms Erdos41.RefinedEllipticScalar.rounding
#print axioms Erdos41.RefinedEllipticScalar.separation
