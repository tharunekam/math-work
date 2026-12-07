import DualAllSnapshots53
namespace Erdos28.Sparse53.Cert53
set_option maxRecDepth 500000
set_option maxHeartbeats 12000000

theorem step40 : run state40 ((batch 1516 1).map (weighted tables)) = state41 := by
  apply eq_of_sameState
  decide +kernel
end Erdos28.Sparse53.Cert53
#print axioms Erdos28.Sparse53.Cert53.step40
