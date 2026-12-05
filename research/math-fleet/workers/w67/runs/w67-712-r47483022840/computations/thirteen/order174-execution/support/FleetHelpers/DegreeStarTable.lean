import FleetHelpers.CoreDegreeFrontier

namespace FleetHelpers.DegreeStarTable

open FleetHelpers.CoreDegreeFrontier FleetHelpers.DegreeCertificate

/-- Positions of all pairs and triples incident to the same vertex. -/
def entry (n u : Nat) : List Nat × List Nat :=
  (star (pairs n) u, star (triples n) u)

def table (n : Nat) : List (List Nat × List Nat) :=
  (List.range n).map (entry n)

def cutsWith (rows : List (List Nat × List Nat)) (size mask want : Nat) : List DegreeCut :=
  rows.map fun row => ⟨row.1, want - degreeCount size mask row.2⟩

/-- One fixed table certifies every labeled base mask on the same vertex set. -/
theorem minimumCuts_eq {n size : Nat} {rows : List (List Nat × List Nat)}
    (hr : table n = rows) (hs : (triples n).length = size) (mask want : Nat) :
    minimumCuts n mask want = cutsWith rows size mask want := by
  cases hr
  cases hs
  simp only [minimumCuts, cutsWith, table, List.map_map, Function.comp_def, entry]

end FleetHelpers.DegreeStarTable
