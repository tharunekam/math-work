import Mathlib

/- Append after the composite oracle and all three certificate files.
   These kernel equalities benchmark numeric computation only; they do not
   instantiate the semantic hypotheses of close_sound. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FleetCertificate

def benchmarkLeaf64 : State :=
  ⟨[31, 127, 1723, 9007, 16381, 131071], 70, 131072⟩

theorem benchmark_leaf64 : leafOK W20CompositeOracle.isComposite benchmarkLeaf64 = true := by
  decide +kernel

#print axioms benchmark_leaf64

theorem benchmark_root_cap : leafOK W20CompositeOracle.isComposite no383Initial = false := by
  decide +kernel

#print axioms benchmark_root_cap

theorem benchmark_root_children :
    (children W20CompositeOracle.isComposite no383Initial).map List.length = some 14 := by
  decide +kernel

#print axioms benchmark_root_children

end FleetCertificate
