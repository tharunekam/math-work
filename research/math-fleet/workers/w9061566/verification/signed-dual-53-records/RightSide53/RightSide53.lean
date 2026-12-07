import ConcreteTables53
import Certificate53Records

namespace Erdos28.Sparse53.Cert53

noncomputable def finalState : State :=
  run (initial (10^26) objective) (ledger.map (weighted tables))

set_option maxRecDepth 500000 in
set_option maxHeartbeats 12000000 in
theorem actual_rhs : finalState.rhs = -166404148376316561963975928283 := by
  decide +kernel

end Erdos28.Sparse53.Cert53

#print axioms Erdos28.Sparse53.Cert53.actual_rhs
