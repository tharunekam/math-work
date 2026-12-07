import ResidualGeometries

namespace Erdos132.ResidualScreen
open Erdos132.TenResidualExtensions
set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem case004b0_0 : shard geo004b0 case004b0 0=true := by decide +kernel
private theorem case004b0_1 : shard geo004b0 case004b0 1=true := by decide +kernel
private theorem case004b0_2 : shard geo004b0 case004b0 2=true := by decide +kernel
private theorem case004b0_3 : shard geo004b0 case004b0 3=true := by decide +kernel
private theorem case004b0_4 : shard geo004b0 case004b0 4=true := by decide +kernel
private theorem case004b0_5 : shard geo004b0 case004b0 5=true := by decide +kernel
private theorem case004b0_6 : shard geo004b0 case004b0 6=true := by decide +kernel
private theorem case004b0_7 : shard geo004b0 case004b0 7=true := by decide +kernel
private theorem case004b0_8 : shard geo004b0 case004b0 8=true := by decide +kernel
private theorem case004b0_9 : shard geo004b0 case004b0 9=true := by decide +kernel

theorem case004b0_screen : (List.range 10).all (shard geo004b0 case004b0)=true := by
  simp only [show List.range 10=[0,1,2,3,4,5,6,7,8,9] by decide,List.all_cons,List.all_nil,
    case004b0_0,case004b0_1,case004b0_2,case004b0_3,case004b0_4,case004b0_5,case004b0_6,case004b0_7,case004b0_8,case004b0_9,Bool.true_and]

end Erdos132.ResidualScreen
#print axioms Erdos132.ResidualScreen.case004b0_screen
