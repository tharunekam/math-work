import ResidualGeometries

namespace Erdos132.ResidualScreen
open Erdos132.TenResidualExtensions
set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem case025b0_0 : shard geo025b0 case025b0 0=true := by decide +kernel
private theorem case025b0_1 : shard geo025b0 case025b0 1=true := by decide +kernel
private theorem case025b0_2 : shard geo025b0 case025b0 2=true := by decide +kernel
private theorem case025b0_3 : shard geo025b0 case025b0 3=true := by decide +kernel
private theorem case025b0_4 : shard geo025b0 case025b0 4=true := by decide +kernel
private theorem case025b0_5 : shard geo025b0 case025b0 5=true := by decide +kernel
private theorem case025b0_6 : shard geo025b0 case025b0 6=true := by decide +kernel
private theorem case025b0_7 : shard geo025b0 case025b0 7=true := by decide +kernel
private theorem case025b0_8 : shard geo025b0 case025b0 8=true := by decide +kernel
private theorem case025b0_9 : shard geo025b0 case025b0 9=true := by decide +kernel

theorem case025b0_screen : (List.range 10).all (shard geo025b0 case025b0)=true := by
  simp only [show List.range 10=[0,1,2,3,4,5,6,7,8,9] by decide,List.all_cons,List.all_nil,
    case025b0_0,case025b0_1,case025b0_2,case025b0_3,case025b0_4,case025b0_5,case025b0_6,case025b0_7,case025b0_8,case025b0_9,Bool.true_and]

end Erdos132.ResidualScreen
#print axioms Erdos132.ResidualScreen.case025b0_screen
