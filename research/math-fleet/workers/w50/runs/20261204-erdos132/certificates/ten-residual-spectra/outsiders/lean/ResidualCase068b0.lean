import ResidualGeometries

namespace Erdos132.ResidualScreen
open Erdos132.TenResidualExtensions
set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem case068b0_0 : shard geo068b0 case068b0 0=true := by decide +kernel
private theorem case068b0_1 : shard geo068b0 case068b0 1=true := by decide +kernel
private theorem case068b0_2 : shard geo068b0 case068b0 2=true := by decide +kernel
private theorem case068b0_3 : shard geo068b0 case068b0 3=true := by decide +kernel
private theorem case068b0_4 : shard geo068b0 case068b0 4=true := by decide +kernel
private theorem case068b0_5 : shard geo068b0 case068b0 5=true := by decide +kernel
private theorem case068b0_6 : shard geo068b0 case068b0 6=true := by decide +kernel
private theorem case068b0_7 : shard geo068b0 case068b0 7=true := by decide +kernel
private theorem case068b0_8 : shard geo068b0 case068b0 8=true := by decide +kernel
private theorem case068b0_9 : shard geo068b0 case068b0 9=true := by decide +kernel

theorem case068b0_screen : (List.range 10).all (shard geo068b0 case068b0)=true := by
  simp only [show List.range 10=[0,1,2,3,4,5,6,7,8,9] by decide,List.all_cons,List.all_nil,
    case068b0_0,case068b0_1,case068b0_2,case068b0_3,case068b0_4,case068b0_5,case068b0_6,case068b0_7,case068b0_8,case068b0_9,Bool.true_and]

end Erdos132.ResidualScreen
#print axioms Erdos132.ResidualScreen.case068b0_screen
