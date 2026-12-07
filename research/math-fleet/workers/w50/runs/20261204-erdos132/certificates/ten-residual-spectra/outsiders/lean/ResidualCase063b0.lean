import ResidualGeometries

namespace Erdos132.ResidualScreen
open Erdos132.TenResidualExtensions
set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem case063b0_0 : shard geo063b0 case063b0 0=true := by decide +kernel
private theorem case063b0_1 : shard geo063b0 case063b0 1=true := by decide +kernel
private theorem case063b0_2 : shard geo063b0 case063b0 2=true := by decide +kernel
private theorem case063b0_3 : shard geo063b0 case063b0 3=true := by decide +kernel
private theorem case063b0_4 : shard geo063b0 case063b0 4=true := by decide +kernel
private theorem case063b0_5 : shard geo063b0 case063b0 5=true := by decide +kernel
private theorem case063b0_6 : shard geo063b0 case063b0 6=true := by decide +kernel
private theorem case063b0_7 : shard geo063b0 case063b0 7=true := by decide +kernel
private theorem case063b0_8 : shard geo063b0 case063b0 8=true := by decide +kernel
private theorem case063b0_9 : shard geo063b0 case063b0 9=true := by decide +kernel

theorem case063b0_screen : (List.range 10).all (shard geo063b0 case063b0)=true := by
  simp only [show List.range 10=[0,1,2,3,4,5,6,7,8,9] by decide,List.all_cons,List.all_nil,
    case063b0_0,case063b0_1,case063b0_2,case063b0_3,case063b0_4,case063b0_5,case063b0_6,case063b0_7,case063b0_8,case063b0_9,Bool.true_and]

end Erdos132.ResidualScreen
#print axioms Erdos132.ResidualScreen.case063b0_screen
