import ResidualGeometries

namespace Erdos132.ResidualScreen
open Erdos132.TenResidualExtensions
set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem case020b1_0 : shard geo020b1 case020b1 0=true := by decide +kernel
private theorem case020b1_1 : shard geo020b1 case020b1 1=true := by decide +kernel
private theorem case020b1_2 : shard geo020b1 case020b1 2=true := by decide +kernel
private theorem case020b1_3 : shard geo020b1 case020b1 3=true := by decide +kernel
private theorem case020b1_4 : shard geo020b1 case020b1 4=true := by decide +kernel
private theorem case020b1_5 : shard geo020b1 case020b1 5=true := by decide +kernel
private theorem case020b1_6 : shard geo020b1 case020b1 6=true := by decide +kernel
private theorem case020b1_7 : shard geo020b1 case020b1 7=true := by decide +kernel
private theorem case020b1_8 : shard geo020b1 case020b1 8=true := by decide +kernel
private theorem case020b1_9 : shard geo020b1 case020b1 9=true := by decide +kernel

theorem case020b1_screen : (List.range 10).all (shard geo020b1 case020b1)=true := by
  simp only [show List.range 10=[0,1,2,3,4,5,6,7,8,9] by decide,List.all_cons,List.all_nil,
    case020b1_0,case020b1_1,case020b1_2,case020b1_3,case020b1_4,case020b1_5,case020b1_6,case020b1_7,case020b1_8,case020b1_9,Bool.true_and]

end Erdos132.ResidualScreen
#print axioms Erdos132.ResidualScreen.case020b1_screen
