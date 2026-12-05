namespace W99.Fixed
open SevenFixed

def rough (a : Nat) (X : List Nat) (L : Nat) : Bool :=
  let W := (opens (anchor := a) X).map (fun p => max L (2*p-1)) ++ List.replicate (ledgerLeft X) L
  Nat.blt ((2^256+1)*2188*succProd X*succProd W*(L+1))
    (2*2^256*2187*X.prod*precProd W*(L-3))

def ceiling (a : Nat) (X : List Nat) : Nat → Nat → Nat
  | 0, h => h
  | f+1, h => if rough a X h then h else ceiling a X f (2*h)

def boundary (a : Nat) (X : List Nat) (N : Nat) : Nat :=
  let low := max 5 N
  let ok := fun u => SevenFixedStrong.sharpOk (anchor := a) X u (16*u)
  if ok low then low else
    let H := SevenHigh.RankPacking.roundCeiling N (ceiling a X 512 low)
    let candidates := SevenFixed.Packing.branchPrimes a X low H
    ((candidates.flatMap (fun p => [p,p+1])).find? ok).getD H

def tree (a : Nat) (choose : List Nat → Nat → Nat) : Nat → List Nat → Nat → SharpCert
  | 0, _, _ => .cut
  | f+1, X,N =>
    let U := choose X N
    .node U (16*U) ((SevenFixed.Packing.branchPrimes a X N U).map fun p =>
      (p,tree a choose f (p::X) (p+1)))

end W99.Fixed
