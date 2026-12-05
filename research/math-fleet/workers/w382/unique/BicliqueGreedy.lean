import BicliqueCaps

namespace Erdos142Interval90.BicliqueGreedy

open FourTermInterval FourTermInterval.Packing Erdos142Interval90.BicliqueCover Erdos142Interval90.BicliqueCaps

/-- Decreasing common difference, then increasing first term. -/
def stepFirst (w : Nat) : List (Nat × Nat) :=
  (List.range ((w-1)/3)).reverse.flatMap fun k =>
    (List.range (w-3*(k+1))).map fun a => (a,k+1)

/-- Decreasing first term, then increasing common difference. -/
def startFirst (w : Nat) : List (Nat × Nat) :=
  (List.range w).reverse.flatMap fun a =>
    (List.range ((w-1-a)/3)).map fun k => (a,k+1)

def rowBits (a d : Nat) : Nat := (2^a) ||| (2^(a+d)) ||| (2^(a+2*d)) ||| (2^(a+3*d))

/-- Extract at most three disjoint progressions whose four points are still available. -/
def pack : List (Nat × Nat) → Nat → Nat → List (Nat × Nat)
  | _, _, 0 => []
  | [], _, _ => []
  | (a,d)::xs, m, f+1 =>
      let bits := rowBits a d
      if (m &&& bits) = bits then (a,d) :: pack xs (m ^^^ bits) f
      else pack xs m (f+1)

def entry (w : Nat) (rs : List (Nat × Nat)) (m : Nat) : Option (Nat × Certificate) :=
  let rows := pack rs m 3
  some (count m.testBit 0 w - rows.length, .packing rows)

def upper (w uniform m : Nat) : Nat :=
  min uniform (min (certifiedCap w (entry w (stepFirst w)) m) (certifiedCap w (entry w (startFirst w)) m))

/-- Both scans are checked by the original interval packing theorem. -/
theorem sound {w u : Nat} (uniform : ∀ s : Nat → Bool, Free s w → count s 0 w ≤ u) :
    SoundCaps w (upper w u) :=
  min_sound (fun _ s h _ => uniform s h)
    (min_sound (certified_sound w (entry w (stepFirst w))) (certified_sound w (entry w (startFirst w))))

set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- These two masks need opposite scan orders to reach the thirteen-point bound. -/
theorem two_orders : upper 23 14 3729279 = 13 ∧ upper 23 14 5455583 = 13 := by
  constructor <;> decide +kernel

#print axioms sound
#print axioms two_orders

end Erdos142Interval90.BicliqueGreedy
