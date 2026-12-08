import RealRootCoverCore

namespace Erdos132.ConicParameterCover
open Erdos132.RealRootCover (Coeffs hom signed gap tail)

structure Interval where
  lo : Int
  hi : Int
  bay : Bool
  sign : Int
  root : Nat

structure Packet where
  p : Coeffs
  den : Int
  start : Int
  stop : Int
  lower : Int
  upper : Int
  intervals : List Interval

def leftTail (m : Packet) : Bool := signed (hom m.p [m.start,-1] [m.den]) m.lower

def chain (m : Packet) (lo : Int) : List Interval → Bool
  | [] => decide (lo=m.stop)
  | b::bs => (decide (lo=b.lo ∧ b.lo<b.hi) && (b.bay || gap m.p m.den b.lo b.hi b.sign)) &&
      chain m b.hi bs

def certified (m : Packet) : Bool :=
  (leftTail m && chain m m.start m.intervals) && tail m.p m.den m.stop m.upper

end Erdos132.ConicParameterCover
