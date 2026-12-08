import PhysicalConicCoordinateCore
import ConicParameterRootCover
import PhysicalObserverIntervalCore

namespace Erdos132.ConicFiber
open Erdos132.RealRootCover (Coeffs)
open Erdos132.ConicFrame (Diagram xrow yrow)
open Erdos132.RoundedInterval (Box whole zero add mul root nearCenter)
open Erdos132.ObserverInterval (times divided)

def integer (D n : Int) : Box := whole (D*n) (D*n)

def horner (D : Int) (b : Box) : Coeffs → Box
  | [] => zero
  | a::p => add (integer D a) (mul D b (horner D b p))

def hornerOK (D : Int) (b : Box) : Coeffs → Bool
  | [] => true
  | _::p => (mul D b (horner D b p)).ok && hornerOK D b p

structure Fiber where
  D : Int
  lo : Int
  hi : Int
  centers : List (Int × Int)

def interval (E : Fiber) : Box := whole E.lo E.hi
def center (E : Fiber) (n : Nat) : Int × Int := E.centers.getD n (0,0)

def point (C : Diagram) (E : Fiber) (n : Nat) : Box × Box :=
  let b:=interval E
  let p:=horner E.D b (xrow C n)
  let q:=horner E.D b (yrow C n)
  let s:=times 6 (horner E.D b C.common)
  (divided E.D (add (times 2 p) q) s,divided E.D (mul E.D (root E.D (integer E.D 3)) q) s)

def pinOK (C : Diagram) (E : Fiber) (n : Nat) : Bool :=
  let b:=interval E
  let y:=horner E.D b (yrow C n)
  let sqr:=root E.D (integer E.D 3)
  let p:=point C E n
  let c:=center E n
  (hornerOK E.D b (xrow C n) && hornerOK E.D b (yrow C n)) &&
  ((mul E.D sqr y).ok && p.1.ok && p.2.ok) &&
  (nearCenter E.D 10000000000 3 c.1 p.1 && nearCenter E.D 10000000000 3 c.2 p.2)

def valid (C : Diagram) (E : Fiber) : Bool :=
  ((decide (0<E.D ∧ E.lo≤E.hi ∧ E.centers.length=7) &&
    (root E.D (integer E.D 3)).ok) &&
    hornerOK E.D (interval E) C.common) && (List.range 7).all (pinOK C E)

end Erdos132.ConicFiber
