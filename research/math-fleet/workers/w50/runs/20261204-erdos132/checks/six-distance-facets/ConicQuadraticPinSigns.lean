import ConicFiberCoordinateCore

namespace Erdos132.ConicFiber
open Erdos132.RealRootCover (Coeffs add sub scale)
open Erdos132.ConicFrame (Diagram xrow yrow)

/-- The numerator of a quadratic after t=(lo+(hi-lo)u)/D.
For 0≤u≤1 each nonconstant term contributes at least min(0,coefficient). -/
def lowerQuadratic (D lo hi a b c : Int) : Int :=
  let width:=hi-lo
  a*D^2+b*D*lo+c*lo^2 + min 0 ((b*D+2*c*lo)*width) + min 0 (c*width^2)

def signedPositive (E : Fiber) (p : Coeffs) : Bool :=
  decide (p.length≤3 ∧ 0<lowerQuadratic E.D E.lo E.hi (p.getD 0 0) (p.getD 1 0) (p.getD 2 0))

def boundaries (C : Diagram) (E : Fiber) (i : Nat) : List Coeffs :=
  let cx:=(center E i).1
  let cy:=(center E i).2
  let x:=scale 10000000000 (add (scale 2 (xrow C i)) (yrow C i))
  let y:=fun h=>scale (10000000000*h) (yrow C i)
  let lo:=scale (6*E.D*(cy-3)) C.common
  let hi:=scale (6*E.D*(cy+3)) C.common
  [sub x (scale (6*(cx-3)) C.common),sub (scale (6*(cx+3)) C.common) x,
   sub (y sqrtLo) lo,sub hi (y sqrtLo),sub (y (sqrtLo+1)) lo,sub hi (y (sqrtLo+1))]

def signedPins (C : Diagram) (E : Fiber) : Bool :=
  decide (0<E.D ∧ E.lo<E.hi ∧ E.centers.length=7) && sqrtOK E.D &&
    signedPositive E C.common && (List.range 7).all (fun i=>(boundaries C E i).all (signedPositive E))

end Erdos132.ConicFiber
