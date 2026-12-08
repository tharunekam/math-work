import GramConsequenceTrace
import ReflectedGramCore

namespace Erdos132.PositiveGramPacket
open Erdos132.ReflectedSparse
open Erdos132.GramConsequence
open Erdos132.ReflectedPattern (primeKey digit minor)

def hue (c : Nat) : Poly :=
  if c = 0 then constant 1 else indeterminate (primeKey (c-1))

def table (n k word i j : Nat) : Poly :=
  let a := i % n
  let b := j % n
  if a = b then [] else hue (digit n word a b % k)

/-- Every nonconstant squared length and each difference from an earlier hue.
The first squared length has been normalized to one. -/
def allowed (k : Nat) : List Poly :=
  (List.range (k-1)).flatMap fun j =>
    hue (j+1) :: (List.range (j+1)).map (fun i => sub (hue (j+1)) (hue i))

structure Packet where
  n : Nat
  k : Nat
  word : Nat
  minors : List Nat
  rows : List Row
  goals : List (Nat × Poly)

def initial (p : Packet) : List Poly := p.minors.map (minor (table p.n p.k p.word))

def valid (p : Packet) : Bool :=
  checked (allowed p.k) (initial p) p.rows &&
    p.goals.all (fun goal =>
      isZero (sub (read goal.1 (finalPool (initial p) p.rows)) goal.2))

end Erdos132.PositiveGramPacket
