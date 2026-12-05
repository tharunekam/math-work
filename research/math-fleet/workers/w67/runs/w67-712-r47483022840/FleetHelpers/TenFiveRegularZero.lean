import FleetHelpers.FiveCoverSearchPrune
import FleetHelpers.FiveCoverPivot

/-! Terminal certificates for four regular ten-point parents containing an
uncovered pair. The native roster classification is a separate obligation.
No degree ceiling is required for the terminal transversal obstruction. -/
namespace FleetHelpers.TenFiveRegularZero

open FleetHelpers.SixVertex (subsetsOfSize)
open FleetHelpers.FiveCoverPivot (pairCode)
open FleetHelpers.FiveCoverSearchPrune (search search_complete)

def roster : List (List (List Nat)) :=
  [[[0,1,2],[0,2,3],[0,4,5],[2,4,5],[1,3,6],[1,3,7],[4,6,7],[5,6,7],[0,1,8],[0,2,8],[1,2,8],[0,3,8],[2,3,8],[4,5,8],[1,3,9],[4,6,9],[5,6,9],[4,7,9],[5,7,9],[6,7,9]],[[0,1,2],[0,2,3],[0,4,5],[2,4,5],[1,3,6],[1,3,7],[4,6,7],[5,6,7],[0,1,8],[0,2,8],[1,2,8],[1,4,8],[3,6,8],[3,7,8],[0,4,9],[2,4,9],[3,5,9],[5,6,9],[5,7,9],[6,7,9]],[[0,1,2],[0,2,3],[0,4,5],[2,4,5],[1,3,6],[1,3,7],[4,6,7],[5,6,7],[1,3,8],[4,5,8],[0,6,8],[2,6,8],[0,7,8],[2,7,8],[0,2,9],[1,4,9],[3,4,9],[1,5,9],[3,5,9],[6,7,9]],[[0,1,2],[0,1,3],[0,2,3],[1,2,3],[4,5,6],[4,5,7],[4,6,7],[5,6,7],[0,1,8],[0,2,8],[1,2,8],[0,3,8],[1,3,8],[2,3,8],[4,5,9],[4,6,9],[5,6,9],[4,7,9],[5,7,9],[6,7,9]]]

def parent (i : Fin 4) : List (List Nat) := roster[i.val]?.getD []

def rows (i : Fin 4) : List (List Nat) :=
  ((subsetsOfSize (List.range 10) 4).filter fun q =>
    !( (parent i).any fun e => e.all fun v => q.contains v)).map fun q =>
      (subsetsOfSize q 2).map pairCode

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem no_nine_link : ∀ i : Fin 4, search 9 (rows i) = false := by
  decide +kernel

theorem needs_ten (i : Fin 4) (L : Finset Nat)
    (h : ∀ r ∈ rows i, ∃ x ∈ L, x ∈ r) : 10 ≤ L.card := by
  by_contra hn
  have hc : L.card ≤ 9 := by omega
  have ht := search_complete 9 (rows i) L hc h
  rw [no_nine_link i] at ht
  contradiction

end FleetHelpers.TenFiveRegularZero
