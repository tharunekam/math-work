module
prelude
public import RmsEllipticScalar

@[expose] public section
namespace Erdos41.RmsFirstCellScalar
open RmsEllipticScalar

/-- Signal radius 9976 after both floor losses, against disk radius 10000. -/
def result : Fraction :=
  mul (lower 8192 (2^30) 10 9977 1) ⟨9977^2,10000^2⟩

theorem moment_value : (moment 1).1.num*15=(moment 1).1.den*16 := by decide +kernel

theorem separates : beats result 1506574810968 1000000000000 := by decide +kernel

theorem above_three_halves : beats result 3 2 := by decide +kernel

end Erdos41.RmsFirstCellScalar
#print axioms Erdos41.RmsFirstCellScalar.moment_value
#print axioms Erdos41.RmsFirstCellScalar.separates
#print axioms Erdos41.RmsFirstCellScalar.above_three_halves
