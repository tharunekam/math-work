import PhysicalObserverIntervalCore
import ReflectedGramCore

namespace Erdos132.ObserverPatterns
open Erdos132.RoundedInterval
open Erdos132.ObserverInterval (PointBox pin stride metric det outsideZero brackets excludesCommonCircle)

structure Model where
  word : Nat
  centers : List (Int × Int)

abbrev Triple := Nat × Nat × Nat

def vertices := List.range 7
def hues := List.range 5
def pairs : List (Nat × Nat) :=
  vertices.flatMap fun i=>(vertices.filter (fun j=>decide (i<j))).map (fun j=>(i,j))
def triples : List Triple := pairs.flatMap fun t=>
  (vertices.filter (fun k=>decide (t.2<k))).map (fun k=>(t.1,t.2,k))

def site (M : Model) (i : Nat) : PointBox := pin (M.centers.getD i (0,0))

def pairHue (M : Model) (p : Nat × Nat) : Nat :=
  ReflectedPattern.digit 7 M.word p.1 p.2

def pairRadius (M : Model) (p : Nat × Nat) : Box := metric stride (site M p.1) (site M p.2)

def allBounds : List Box → Box
  | [] => ⟨(0,0),false⟩
  | p::ps => ps.foldl brackets p

def palette (M : Model) (c : Nat) : Box :=
  allBounds ((pairs.filter (fun p=>pairHue M p == c)).map (pairRadius M))

def outerRadius (M : Model) : Box :=
  let old:=hues.map (palette M)
  whole (old.foldl (fun z b=>max z (lower b)) 0)
        (9*(old.foldl (fun z b=>max z (upper b)) 0))

def determinant (M : Model) (t : Triple) : Box :=
  det stride (site M t.1) (site M t.2.1) (site M t.2.2)

def usable (M : Model) (t : Triple) : Bool := outsideZero (determinant M t)

def triangleCheck (M : Model) (t : Triple) : Bool :=
  (determinant M t).ok && (usable M t ||
    excludesCommonCircle stride (site M t.1) (site M t.2.1) (site M t.2.2) (outerRadius M))

def bit (mask i : Nat) : Bool := (mask >>> i) % 2 == 1

def coversFive (good : List Triple) (mask : Nat) : Bool :=
  let old:=vertices.filter (bit mask)
  decide (old.length<5) || good.any (fun t=>bit mask t.1 && bit mask t.2.1 && bit mask t.2.2)

def seedCharts (M : Model) : Bool :=
  let K:=palette M
  let good:=triples.filter (usable M)
  decide (M.centers.length=7) &&
    pairs.all (fun p=>(pairRadius M p).ok && decide (pairHue M p<5)) &&
    hues.all (fun c=>(K c).ok && decide (0<lower (K c))) &&
    hues.all (fun c=>(List.range c).all (fun j=>disjoint (K c) (K j))) &&
    (outerRadius M).ok && triples.all (triangleCheck M) &&
    (List.range 128).all (coversFive good)

end Erdos132.ObserverPatterns
