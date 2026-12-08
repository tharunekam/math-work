import Std

namespace Erdos132.F49Spectral

def residues : List Nat := List.range 49

def atDifference (v h : Nat) : Nat :=
  (v % 7 + 7 - h % 7) % 7 + 7 * ((v / 7 + 7 - h / 7) % 7)

def unit : List Nat := [1,6,7,16,19,37,40,42]

def advance (v : Array Int) : Array Int :=
  (residues.map (fun x => (unit.map (fun h => v[atDifference x h]!)).sum)).toArray

def step (h : Array Int) (c : Int) : Array Int :=
  let a := advance h
  a.set! 0 (a[0]! + c)

def column : Array Int :=
  ([1,1,-20,1,92,-20,-104] : List Int).foldl step (Array.replicate 49 0)

def budget (t u : Nat) : Bool :=
  let s := 2*t+u
  decide (15*t+4*u ≤ 7*s ∨ 53*s*s+1323*(s+2*t) < 980*(7*s+1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem unit_column : column = Array.replicate 49 4472 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem no_seven_hue_tile : (List.range 37).all (fun t =>
    (List.range (50-t)).all (budget t)) = true := by decide +kernel

end Erdos132.F49Spectral

#print axioms Erdos132.F49Spectral.unit_column
#print axioms Erdos132.F49Spectral.no_seven_hue_tile
