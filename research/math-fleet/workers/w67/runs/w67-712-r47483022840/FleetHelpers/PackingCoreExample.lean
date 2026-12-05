import FleetHelpers.CoreDegreeFrontier
import FleetHelpers.ResidualPackingExample

namespace FleetHelpers.PackingCoreExample
open FleetHelpers.CoreDegreeFrontier
open FleetHelpers.ResidualPacking FleetHelpers.ResidualPackingExample

/-- Lexicographic mask of the actual 134-edge order-twelve parent. -/
def old : Nat := 830656490541582697829869071797615648772459360232386228518488304966

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem original_clauses : clauses = triangleClauses 12 old := by decide +kernel

/-- The stored branch excludes a genuine legal link of the canonical numeric
geometry, including its exact total cardinality and all original old triples. -/
theorem excludes_legal_link (m : Nat) (lawful : Legal 12 old m)
    (fixed_bits : ∀ i, i ∉ available → m.testBit i = decide (i ∈ fixed))
    (size : 40 ≤ ((List.range 66).filter (fun i => m.testBit i)).length) : False := by
  apply no_completion (fun i => m.testBit i) _ fixed_bits size
  intro q hq
  rw [original_clauses] at hq
  obtain ⟨i,hi,_,absent⟩ := lawful q hq
  exact ⟨i,hi,absent⟩

#print axioms excludes_legal_link
end FleetHelpers.PackingCoreExample
