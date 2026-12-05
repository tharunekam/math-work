import FleetHelpers.FiveCoverSearchPrune
import FleetHelpers.FiveCoverPivot

/-! The explicit optimal eleven-point parent has no ten-pair extension.
This is a candidate finite certificate about this particular parent,
not a census of all optimal eleven-point parents. -/
namespace FleetHelpers.TwelveFiveParentLink

open FleetHelpers.SixVertex (subsetsOfSize)
open FleetHelpers.FiveCoverPivot (pairCode)
open FleetHelpers.FiveCoverSearchPrune (search search_complete)

def parent : List (List Nat) :=
  [[1,2,3],[0,2,4],[3,4,5],[0,3,6],[1,5,6],[0,2,7],
   [1,3,7],[0,4,7],[2,4,7],[2,6,7],[1,4,8],[0,5,8],
   [2,6,8],[2,7,8],[6,7,8],[0,1,9],[2,5,9],[4,6,9],
   [5,7,9],[3,8,9],[0,1,10],[2,5,10],[4,6,10],[5,7,10],
   [3,8,10],[0,9,10],[1,9,10],[3,9,10],[8,9,10]]

def caps : List (List Nat) :=
  (subsetsOfSize (List.range 11) 4).filter fun q =>
    !(parent.any fun e => e.all fun v => q.contains v)

def rows : List (List Nat) :=
  caps.map fun q => (subsetsOfSize q 2).map pairCode

theorem cap_count : rows.length = 124 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem no_ten : search 10 rows = false := by decide +kernel

theorem needs_eleven (L : Finset Nat)
    (h : ∀ row ∈ rows, ∃ x ∈ L, x ∈ row) : 11 ≤ L.card := by
  by_contra hn
  have h10 : L.card ≤ 10 := by omega
  have ht := search_complete 10 rows L h10 h
  rw [no_ten] at ht
  contradiction

end FleetHelpers.TwelveFiveParentLink
