import FleetHelpers.ResidualPacking

/-! Observed branch in the first 134-edge 12-vertex parent of the order-13
174-edge search. Eight link edges have been fixed present and forty pair
indices remain free. Nine edge-disjoint forbidden triangles among those
free pairs leave room for only 31 additional present bits. All arrays below
are derived directly from the recorded lexicographic triple and pair masks. -/

namespace FleetHelpers.ResidualPackingExample
open FleetHelpers.ResidualPacking

def clauses : List Clause := [[0,2,12],[0,3,13],[0,7,17],[0,9,19],[1,2,21],[1,3,22],[1,5,24],[1,6,25],[1,7,26],[1,9,28],[1,10,29],[2,3,30],[2,4,31],[2,5,32],[2,8,35],[2,10,37],[3,4,38],[3,5,39],[3,8,42],[3,10,44],[4,5,45],[4,6,46],[4,7,47],[4,9,49],[4,10,50],[5,6,51],[5,7,52],[5,10,55],[6,7,56],[6,8,57],[6,10,59],[7,8,60],[7,10,62],[8,9,63],[11,12,21],[11,13,22],[11,15,24],[11,16,25],[11,17,26],[11,20,29],[12,14,31],[12,15,32],[12,18,35],[12,19,36],[12,20,37],[13,14,38],[13,15,39],[13,18,42],[13,19,43],[13,20,44],[14,15,45],[14,16,46],[14,17,47],[14,20,50],[15,16,51],[15,17,52],[15,20,55],[16,17,56],[16,18,57],[16,19,58],[16,20,59],[17,18,60],[17,19,61],[17,20,62],[21,23,31],[21,25,33],[21,26,34],[21,27,35],[21,28,36],[22,23,38],[22,25,40],[22,26,41],[22,27,42],[22,28,43],[23,24,45],[23,29,50],[24,27,53],[24,28,54],[25,27,57],[25,28,58],[26,27,60],[26,28,61],[27,29,64],[28,29,65],[30,33,40],[30,36,43],[31,33,46],[31,34,47],[31,35,48],[31,36,49],[32,33,51],[32,34,52],[32,35,53],[32,36,54],[33,34,56],[33,37,59],[34,37,62],[35,36,63],[35,37,64],[36,37,65],[38,40,46],[38,41,47],[38,42,48],[38,43,49],[39,40,51],[39,41,52],[39,42,53],[39,43,54],[40,41,56],[40,44,59],[41,44,62],[42,43,63],[42,44,64],[43,44,65],[45,48,53],[45,49,54],[46,48,57],[46,49,58],[47,48,60],[47,49,61],[48,50,64],[49,50,65],[51,53,57],[51,54,58],[52,53,60],[52,54,61],[53,55,64],[54,55,65],[57,58,63],[57,59,64],[58,59,65],[60,61,63],[60,62,64],[61,62,65]]
def available : List Nat := [0,2,3,4,5,6,7,8,9,10,12,13,14,15,16,17,18,19,20,30,31,32,33,34,35,36,37,39,44,46,47,48,49,51,52,55,56,59,62,63]
def fixed : List Nat := [22,23,24,25,26,27,28,29]
def packing : List Clause := [[0,2,12],[3,5,39],[4,6,46],[7,10,62],[8,9,63],[13,20,44],[14,17,47],[15,16,51],[31,35,48]]

private theorem decompose (l free yes : List Nat) (chosen : Nat → Bool)
    (agrees : ∀ i, i ∉ free → chosen i = decide (i ∈ yes)) :
    (l.filter chosen).length =
      ((l.filter fun i => decide (i ∈ free)).filter chosen).length +
      (l.filter fun i => decide (i ∉ free ∧ i ∈ yes)).length := by
  induction l with
  | nil => rfl
  | cons i rest ih =>
    by_cases hi : i ∈ free
    · cases h : chosen i <;> simp [hi,h,ih] <;> omega
    · have h := agrees i hi
      by_cases hy : i ∈ yes <;> simp [hi,h,hy,ih] <;> omega

/-- Every actual 66-bit candidate extending this partial assignment is
too small to add all 40 required link edges to the 134-edge parent. -/
theorem no_completion (chosen : Nat → Bool) (legal : Hits clauses chosen)
    (agrees : ∀ i, i ∉ available → chosen i = decide (i ∈ fixed))
    (size : 40 ≤ ((List.range 66).filter chosen).length) : False := by
  have support : ((List.range 66).filter fun i => decide (i ∈ available)) = available := by decide
  have assigned : ((List.range 66).filter fun i => decide (i ∉ available ∧ i ∈ fixed)).length = 8 := by decide
  have split := decompose (List.range 66) available fixed chosen agrees
  rw [support,assigned] at split
  exact reject (available := available) (pack := packing) (need := 32) (by decide) (by decide) chosen legal (by omega)

#print axioms no_completion
end FleetHelpers.ResidualPackingExample
