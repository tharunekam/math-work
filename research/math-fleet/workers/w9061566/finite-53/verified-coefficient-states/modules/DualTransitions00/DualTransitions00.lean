import DualAllSnapshots53
namespace Erdos28.Sparse53.Cert53
set_option maxRecDepth 500000
set_option maxHeartbeats 12000000

theorem step00 : run state00 ((batch 0 336).map (weighted tables)) = state01 := by
  apply eq_of_sameState
  decide +kernel
end Erdos28.Sparse53.Cert53
#print axioms Erdos28.Sparse53.Cert53.step00
namespace Erdos28.Sparse53.Cert53
set_option maxRecDepth 500000
set_option maxHeartbeats 12000000

theorem step01 : run state01 ((batch 336 365).map (weighted tables)) = state02 := by
  apply eq_of_sameState
  decide +kernel
end Erdos28.Sparse53.Cert53
#print axioms Erdos28.Sparse53.Cert53.step01
namespace Erdos28.Sparse53.Cert53
set_option maxRecDepth 500000
set_option maxHeartbeats 12000000

theorem step02 : run state02 ((batch 701 40).map (weighted tables)) = state03 := by
  apply eq_of_sameState
  decide +kernel
end Erdos28.Sparse53.Cert53
#print axioms Erdos28.Sparse53.Cert53.step02
namespace Erdos28.Sparse53.Cert53
set_option maxRecDepth 500000
set_option maxHeartbeats 12000000

theorem step03 : run state03 ((batch 741 1).map (weighted tables)) = state04 := by
  apply eq_of_sameState
  decide +kernel
end Erdos28.Sparse53.Cert53
#print axioms Erdos28.Sparse53.Cert53.step03
namespace Erdos28.Sparse53.Cert53
set_option maxRecDepth 500000
set_option maxHeartbeats 12000000

theorem step04 : run state04 ((batch 742 1).map (weighted tables)) = state05 := by
  apply eq_of_sameState
  decide +kernel
end Erdos28.Sparse53.Cert53
#print axioms Erdos28.Sparse53.Cert53.step04
