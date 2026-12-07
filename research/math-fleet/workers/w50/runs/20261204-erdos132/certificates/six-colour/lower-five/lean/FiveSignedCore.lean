import FiveSeedKeys

namespace Erdos132.FiveSixSeed
open Erdos132.ReflectedPattern (Certificate checked digit)

structure Signed where
  palette : Nat
  certificate : Certificate

def Signed.key (r : Signed) : Key := (r.palette,r.certificate.word)

def Signed.valid (r : Signed) : Bool :=
  decide (0<r.palette ∧ r.palette≤6) && checked 5 r.palette r.certificate &&
  (List.range r.palette).all fun h =>
    (List.range 5).any fun i => (List.range 5).any fun j =>
      decide (i<j ∧ digit 5 r.certificate.word i j % r.palette=h)

end Erdos132.FiveSixSeed
