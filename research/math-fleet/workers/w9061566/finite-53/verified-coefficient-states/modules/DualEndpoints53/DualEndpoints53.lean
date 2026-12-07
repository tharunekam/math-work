import DualAllSnapshots53
namespace Erdos28.Sparse53.Cert53
set_option maxRecDepth 500000
set_option maxHeartbeats 12000000

theorem initialState : initial (10^26) objective = state00 := by
  apply eq_of_sameState
  decide +kernel
end Erdos28.Sparse53.Cert53
#print axioms Erdos28.Sparse53.Cert53.initialState
namespace Erdos28.Sparse53.Cert53
set_option maxRecDepth 500000
set_option maxHeartbeats 12000000

theorem packedBox : state41.coeff.boxMin lo hi = -114104894902444616198194649541 := by decide +kernel
end Erdos28.Sparse53.Cert53
#print axioms Erdos28.Sparse53.Cert53.packedBox
