module
prelude
public import RmsEllipticScalar

@[expose] public section
namespace Erdos41.RmsCompressedHorizonScalar
open RmsEllipticScalar

def A : Nat := 2^28
def J : Nat := 16000*A
def radius : Nat := A
def rho : Nat := 2^30

def signalBracket : Fraction :=
  let r : Fraction := ⟨A-1,A⟩
  let alpha := pow r 2
  let width := sub (whole 1) alpha
  let theta := div (mul alpha (sub (moment 12).1 ⟨2,2^40⟩)) width
  let loss := mul ⟨7,3⟩ (add (div (whole (A/16)) width) (div alpha (pow width 2)))
  sub (mul (whole J) (sub (mul (whole 2) theta) (whole 1))) loss

def result : Fraction :=
  let r : Fraction := ⟨A-1,A⟩
  let gap := sub (whole 1) (pow r 4)
  let time := sub (whole 1) (pow r 12)
  let cost := mul (whole (radius^2)) (mul (add (mul (whole (8*J)) gap) (whole 16))
    (add (mul (whole J) time) (whole 2)))
  let signal := mul (mul (whole (2*(radius-1)^2)) (pow r 12)) (pow signalBracket 2)
  mul (div (mul (pow gap 4) signal) cost) ⟨(rho-1)^6,(rho+1)^2*rho^4⟩

theorem positive_bracket : 0<signalBracket.num ∧ 0<signalBracket.den := by decide +kernel
theorem price : beats result 31 20 := by decide +kernel
theorem scaled_ratio : beats result 1550003946954 1000000000000 := by decide +kernel

end Erdos41.RmsCompressedHorizonScalar
#print axioms Erdos41.RmsCompressedHorizonScalar.positive_bracket
#print axioms Erdos41.RmsCompressedHorizonScalar.price
#print axioms Erdos41.RmsCompressedHorizonScalar.scaled_ratio
