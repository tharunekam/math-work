prelude
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.List.Range
import Init.Data.List.Lemmas

/-! Restrictions on the internal line orbits of prime-order automorphisms
in a Steiner triple system with 13-point triangle hulls. The file checks
the finite affine representatives described in PRIME_ORBITS.md. -/

namespace MO460505.PrimeOrbit

abbrev Triple := Nat × Nat × Nat

def bit (i : Nat) := 1 <<< i

def shiftLine (p d : Nat) (line : Triple) : Triple :=
  ((line.1 + d) % p, (line.2.1 + d) % p, (line.2.2 + d) % p)

def addThird (seen : Nat) (line : Triple) : Nat :=
  let (a,b,c) := line
  let sa := seen.testBit a
  let sb := seen.testBit b
  let sc := seen.testBit c
  if (sa && sb) || (sb && sc) || (sc && sa) then
    seen ||| bit a ||| bit b ||| bit c
  else seen

def sweep (p : Nat) (orbits : List Triple) (seen : Nat) : Nat :=
  orbits.foldl (fun known line =>
    (List.range p).foldl (fun s d => addThird s (shiftLine p d line)) known) seen

def grow (p : Nat) (orbits : List Triple) : Nat → Nat → Nat
  | 0, seen => seen
  | fuel + 1, seen =>
    let next := sweep p orbits seen
    if next == seen then seen else grow p orbits fuel next

def fills (p : Nat) (lines : List Triple) (last : Nat) : Bool :=
  grow p lines p (bit 0 ||| bit 1 ||| bit last) == (1 <<< p) - 1

theorem seven : fills 7 [(0,1,3)] 2 = true := by decide
theorem eleven : fills 11 [(0,1,3)] 2 = true := by decide
set_option maxRecDepth 50000 in
theorem nineteen_single : fills 19 [(0,1,3)] 2 = true := by decide

def pairRepresentatives : List (Triple × Triple × Nat) :=
  [((0,1,3),(0,4,9),2), ((0,1,3),(0,4,10),2), ((0,1,3),(0,4,11),2),
   ((0,1,3),(0,4,13),2), ((0,1,3),(0,5,11),2), ((0,1,3),(0,5,13),2),
   ((0,1,4),(0,2,8),2), ((0,1,4),(0,2,9),2), ((0,1,4),(0,2,11),2),
   ((0,1,4),(0,2,12),2), ((0,1,8),(0,2,5),2), ((0,1,8),(0,2,16),3)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 50000 in
theorem nineteen_pairs :
    pairRepresentatives.all (fun r => fills 19 [r.1, r.2.1] r.2.2) = true := by decide

#print axioms seven
#print axioms eleven
#print axioms nineteen_single
#print axioms nineteen_pairs

end MO460505.PrimeOrbit
