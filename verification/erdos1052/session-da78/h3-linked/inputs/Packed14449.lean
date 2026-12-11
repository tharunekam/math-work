import PureNumericDefault

/-! Exact packed Boolean and its semantic consequence for a single registered row. -/
namespace H3Check14449
open WitegForest WitegNumericInstructions

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .sixHoles 14449 0x1e03efabb5b747afeefeaba3bfff563abaeb5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b3d = true := by
  decide +kernel

theorem closed : (searchMode 14449 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

#print axioms accepted
#print axioms closed
end H3Check14449
