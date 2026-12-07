module

public import Init

@[expose] public section
namespace Erdos41.MultiplierBoundaryCensus

/-- Slot i denotes L + i - 5, from L-5 through L+6. -/
def present (mask i : Nat) : Bool :=
  decide (5 < i) || mask.testBit (5 - i)

/-- Two near-L slots whose sum is retained in a maximal upper spectrum. -/
def formsLink (parity mask i j : Nat) : Bool :=
  decide (i < j) && present mask i && present mask j &&
    decide (i+j ≤ 10+parity) &&
    !((List.range 6).any (fun k => mask.testBit k && decide (i+j+2*k=10)))

def links (parity mask : Nat) : List (Nat × Nat) :=
  (List.range 12).flatMap fun i =>
    ((List.range 12).filter (fun j => formsLink parity mask i j)).map (fun j => (i,j))

/-- Both addends and sums must be unique across the matching of Schur pairs. -/
def passes (parity mask : Nat) : Bool :=
  let ps := links parity mask
  let endpoints := ps.flatMap (fun p => [p.1,p.2])
  let sums := ps.map (fun p => p.1+p.2)
  endpoints.eraseDups.length == endpoints.length &&
    sums.eraseDups.length == sums.length

def accepted (parity : Nat) : List Nat :=
  (List.range 64).filter (passes parity)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem even_masks : accepted 0 = [0,1,2,3] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem odd_masks : accepted 1 = [0,1] := by decide +kernel

/-- Local witness capacity bounds the lowest active multiplier at deficit u. -/
theorem boundary_width (h u : Nat) (capacity : h / 2 ≤ 2 + 2*u) :
    h ≤ 4*u+5 := by omega

#print axioms Erdos41.MultiplierBoundaryCensus.even_masks
#print axioms Erdos41.MultiplierBoundaryCensus.odd_masks
#print axioms Erdos41.MultiplierBoundaryCensus.boundary_width
end Erdos41.MultiplierBoundaryCensus
