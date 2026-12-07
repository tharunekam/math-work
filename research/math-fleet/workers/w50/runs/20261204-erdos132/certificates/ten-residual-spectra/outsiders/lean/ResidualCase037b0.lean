import ResidualGeometries

namespace Erdos132.ResidualScreen
open Erdos132.TenResidualExtensions
set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem case037b0_0 : shard geo037b0 case037b0 0=true := by decide +kernel
private theorem case037b0_1 : shard geo037b0 case037b0 1=true := by decide +kernel
private theorem case037b0_2 : shard geo037b0 case037b0 2=true := by decide +kernel
private theorem case037b0_3 : shard geo037b0 case037b0 3=true := by decide +kernel
private theorem case037b0_4 : shard geo037b0 case037b0 4=true := by decide +kernel
private theorem case037b0_5 : shard geo037b0 case037b0 5=true := by decide +kernel
private theorem case037b0_6 : shard geo037b0 case037b0 6=true := by decide +kernel
private theorem case037b0_7 : shard geo037b0 case037b0 7=true := by decide +kernel
private theorem case037b0_8 : shard geo037b0 case037b0 8=true := by decide +kernel
private theorem case037b0_9 : shard geo037b0 case037b0 9=true := by decide +kernel

theorem case037b0_screen : (List.range 10).all (shard geo037b0 case037b0)=true := by
  simp only [show List.range 10=[0,1,2,3,4,5,6,7,8,9] by decide,List.all_cons,List.all_nil,
    case037b0_0,case037b0_1,case037b0_2,case037b0_3,case037b0_4,case037b0_5,case037b0_6,case037b0_7,case037b0_8,case037b0_9,Bool.true_and]

end Erdos132.ResidualScreen
#print axioms Erdos132.ResidualScreen.case037b0_screen
