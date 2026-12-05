import FleetHelpers.FiveCoverThirteen

/-! Disjoint K5^3 continuation. The two finite link obstructions below
are the terminal checks for the 13-point-size and affine two-link cases
of the eleven-vertex proof. The parent census, affine orbit transport,
and final seven-high/four-low matching census are separate obligations. -/
namespace FleetHelpers.FiveCoverDoubleTerminal

open FleetHelpers.SixVertex (subsetsOfSize)
open FleetHelpers.FiveCoverPivot (affineTriples affineCaps pairCode hitSearch hitSearch_complete)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem thirteen_no_seven :
    hitSearch 7 FleetHelpers.FiveCoverThirteen.rows = false := by decide +kernel

theorem thirteen_link_needs_eight (L : Finset Nat)
    (h : ∀ row ∈ FleetHelpers.FiveCoverThirteen.rows, ∃ x ∈ L, x ∈ row) :
    8 ≤ L.card := by
  by_contra hn
  have h7 : L.card ≤ 7 := by omega
  have htrue := hitSearch_complete 7 _ L h7 h
  rw [thirteen_no_seven] at htrue
  contradiction

def firstLink : List (List Nat) :=
  [[0,3],[0,6],[1,8],[2,7],[3,4],[3,5],[3,6],[4,5]]

def residualTriples : List (List Nat) :=
  (subsetsOfSize (List.range 9) 3).filter fun q =>
    !(affineTriples.any fun e => e.all fun v => q.contains v) &&
    !(firstLink.any fun e => e.all fun v => q.contains v)

/-- The second link cannot touch the saturated vertex 3.
The residual triples encode five-sets using both new vertices. -/
def terminalRows : List (List Nat) :=
  ((residualTriples.filter fun q => q.contains 3) ++
   (residualTriples.filter fun q => !q.contains 3) ++ affineCaps).map fun q =>
    (subsetsOfSize (q.filter fun v => !(v == 3)) 2).map pairCode

theorem residual_count : residualTriples.length = 28 := by decide

theorem terminal_count : terminalRows.length = 82 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem affine_no_second_eight : hitSearch 8 terminalRows = false := by decide +kernel

theorem affine_second_link_needs_nine (L : Finset Nat)
    (h : ∀ row ∈ terminalRows, ∃ x ∈ L, x ∈ row) : 9 ≤ L.card := by
  by_contra hn
  have h8 : L.card ≤ 8 := by omega
  have htrue := hitSearch_complete 8 terminalRows L h8 h
  rw [affine_no_second_eight] at htrue
  contradiction

end FleetHelpers.FiveCoverDoubleTerminal
