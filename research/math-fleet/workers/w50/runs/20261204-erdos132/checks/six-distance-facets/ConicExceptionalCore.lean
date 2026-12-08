import ConicParameterRootCover
import ConicFiberCoordinateCore

namespace Erdos132.ConicFiber
open Erdos132.ConicFrame (Diagram)
open Erdos132.ConicParameterCover (Packet Interval)

structure Model where
  index : Nat
  fiber : Fiber

def aligns (p : Packet) (b : Interval) (E : Fiber) : Bool :=
  decide (E.D=p.den ∧ E.lo=b.lo ∧ E.hi=b.hi)

def complete (p : Packet) (models : List Model) : Bool :=
  p.intervals.all (fun b=> !b.bay || models.any (fun m=>aligns p b m.fiber))

end Erdos132.ConicFiber
