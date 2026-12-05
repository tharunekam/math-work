import SevenFixedStrongData
import SharpFixedPacking

/- Fixed-anchor adaptation of W43 SevenHigh.AutomaticCutoff.boundaryCut.
   The compiler-independent Strong checker verifies the proposed tree. -/
set_option autoImplicit false

namespace W99.Fixed17
open SevenFixed

def rough (X : List Nat) (L : Nat) : Bool :=
  let W := (opens (anchor := 17) X).map (fun p => max L (2*p - 1)) ++
    List.replicate (ledgerLeft X) L
  Nat.blt ((2^256 + 1)*2188*succProd X*succProd W*(L+1))
    (2*2^256*2187*X.prod*precProd W*(L-3))

def ceiling (X : List Nat) : Nat → Nat → Nat
  | 0, h => h
  | fuel+1, h => if rough X h then h else ceiling X fuel (2*h)

def roundCeiling (N U : Nat) : Nat :=
  if U ≤ N then U else
    let d := U-N
    let unit := 2^((d.log2+1)-8)
    let m := (d+unit-1)/unit
    let u := if 255 < m then 2*unit else unit
    N+((d+u-1)/u)*u

def boundary (X : List Nat) (N : Nat) : Nat :=
  let low := max 5 N
  let ok := fun u => SevenFixedStrong.sharpOk (anchor := 17) X u (16*u)
  if ok low then low else
    let H := roundCeiling N (ceiling X 512 low)
    let candidates := Packing.branchPrimes 17 X low H
    let boundaries := candidates.flatMap (fun p => [p, p+1])
    (boundaries.find? ok).getD H

def tree (choose : List Nat → Nat → Nat) : Nat → List Nat → Nat → SharpCert
  | 0, _, _ => .cut
  | fuel+1, X, N =>
    let U := choose X N
    .node U (16*U) ((Packing.branchPrimes 17 X N U).map fun p =>
      (p, tree choose fuel (p::X) (p+1)))

end W99.Fixed17
