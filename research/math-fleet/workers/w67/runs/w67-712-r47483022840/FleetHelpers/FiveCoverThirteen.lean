import FleetHelpers.FiveCoverPivot

/-! Disjoint W67 K5^3 continuation. A second nine-point parent
representative, with thirteen missing triples. All six-pair extensions
fail even with no degree ceiling. The parent enumeration and its
relabeling completeness are separate obligations. -/
namespace FleetHelpers.FiveCoverThirteen

open FleetHelpers.SixVertex (subsetsOfSize)
open FleetHelpers.FiveCoverPivot (pairCode hitSearch hitSearch_complete)

/-- Degree-sorted representative of the thirteen-triple parent class. -/
def parent : List (List Nat) :=
  [[0,1,2],[0,3,4],[1,3,5],[2,3,6],[4,5,6],[1,4,7],
   [2,5,7],[0,6,7],[2,4,8],[0,5,8],[1,6,8],[3,7,8],[6,7,8]]

def caps : List (List Nat) :=
  (subsetsOfSize (List.range 9) 4).filter fun q =>
    !(parent.any fun e => e.all fun v => q.contains v)

def rows : List (List Nat) :=
  caps.map fun q => (subsetsOfSize q 2).map pairCode

theorem cap_count : rows.length = 51 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem no_six : hitSearch 6 rows = false := by decide +kernel

/-- Any set of pair codes hitting all caps has at least seven elements.
The statement deliberately does not assume a bound on degrees. -/
theorem link_needs_seven (L : Finset Nat)
    (h : ∀ row ∈ rows, ∃ x ∈ L, x ∈ row) : 7 ≤ L.card := by
  by_contra hn
  have h6 : L.card ≤ 6 := by omega
  have htrue := hitSearch_complete 6 rows L h6 h
  rw [no_six] at htrue
  contradiction

end FleetHelpers.FiveCoverThirteen
