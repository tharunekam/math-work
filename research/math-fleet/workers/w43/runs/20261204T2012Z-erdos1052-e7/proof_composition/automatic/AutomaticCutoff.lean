import RankPacking

/-! Reconstruct a finite search certificate from a starting state and depth.
The final independent Strong checker validates every generated cutoff. The
bounded search is permitted to fail. The optional holes name states for a
separate mathematical proof, as in the original checker. -/
set_option autoImplicit false

namespace SevenHigh.AutomaticCutoff
open SevenHigh.Packing
open SevenHigh.RankPacking

abbrev Guard := List Nat → Nat → Nat → Bool

/-- Search candidate boundaries. Test the initial lower bound first, so a
terminal state can finish without enumerating the rough upper window. -/
def boundaryCut (guard : Guard) (window : Nat) (X : List Nat) (N : Nat) : Nat :=
  let low := max 5 N
  let ok := fun u => guard X u (window * u)
  if ok low then low else
    let H := roundCeiling N (ceiling X 512 low)
    let candidates := branchPrimes X low H
    let boundaries := candidates.flatMap (fun p => [p, p + 1])
    (boundaries.find? ok).getD H

/-- Deterministic alternative using the frozen generator's quantized bisection. -/
def bisect (guard : Guard) (window : Nat) (X : List Nat) (N : Nat) :
    Nat → Nat → Nat → Nat
  | 0, low, _ => roundCeiling N low
  | fuel + 1, low, high =>
    if high ≤ low || roundCeiling N low == roundCeiling N high then roundCeiling N low else
      let mid := (low + high) / 2
      if guard X mid (window * mid) then bisect guard window X N fuel low mid
      else bisect guard window X N fuel (mid + 1) high

def gridCut (guard : Guard) (window : Nat) (X : List Nat) (N : Nat) : Nat :=
  let low := max 5 N
  if guard X low (window * low) then low else
    bisect guard window X N 512 low (ceiling X 512 low)

/-- Generate an ordinary certificate with no node-by-node serialized payload. -/
def tree (choose : List Nat → Nat → Nat) (window : Nat)
    (holes : List (List Nat × Nat)) : Nat → List Nat → Nat → SharpCert
  | 0, _, _ => .cut
  | fuel+1, X, N =>
    if holes.contains (X, N) then .cut else
      let U := choose X N
      .node U (window*U) ((branchPrimes X N U).map fun p =>
        (p, tree choose window holes fuel (p :: X) (p + 1)))

end SevenHigh.AutomaticCutoff
