import ResidualGeometries

namespace Erdos132.ResidualScreen
open Erdos132.TenResidualExtensions
set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem case020b0_0 : shard geo020b0 case020b0 0=true := by decide +kernel
private theorem case020b0_1 : shard geo020b0 case020b0 1=true := by decide +kernel
private theorem case020b0_2 : shard geo020b0 case020b0 2=true := by decide +kernel
private theorem case020b0_3 : shard geo020b0 case020b0 3=true := by decide +kernel
private theorem case020b0_4 : shard geo020b0 case020b0 4=true := by decide +kernel
private theorem case020b0_5 : shard geo020b0 case020b0 5=true := by decide +kernel
private theorem case020b0_6 : shard geo020b0 case020b0 6=true := by decide +kernel
private theorem case020b0_7 : shard geo020b0 case020b0 7=true := by decide +kernel
private theorem case020b0_8 : shard geo020b0 case020b0 8=true := by decide +kernel
private theorem case020b0_9 : shard geo020b0 case020b0 9=true := by decide +kernel

theorem case020b0_screen : (List.range 10).all (shard geo020b0 case020b0)=true := by
  simp only [show List.range 10=[0,1,2,3,4,5,6,7,8,9] by decide,List.all_cons,List.all_nil,
    case020b0_0,case020b0_1,case020b0_2,case020b0_3,case020b0_4,case020b0_5,case020b0_6,case020b0_7,case020b0_8,case020b0_9,Bool.true_and]

end Erdos132.ResidualScreen
#print axioms Erdos132.ResidualScreen.case020b0_screen
