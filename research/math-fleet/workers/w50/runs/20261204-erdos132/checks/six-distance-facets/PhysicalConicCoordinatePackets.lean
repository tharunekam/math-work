import PhysicalConicPackets
import PhysicalConicCoordinateCore

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Erdos132.ConicGram.Cases
open Erdos132.ConicFrame

def c0001 : Diagram :=
  ⟨[3,3,3],[[1,1,1],[0,0,3],[3],[3,6,3],[3,3,3]],[[3,3,3],[],[0,-9],[9,9],[0,9,9],[9,9,9],[]],[[3,3,3],[],[0,9,9],[0,-9],[9,9],[],[9,9,9]],[1,2,3,4,0]⟩

theorem c0001_normalized : ready f0001 c0001 := by decide

def c0104 : Diagram :=
  ⟨[24,-12,2],[[24,-12,2],[0,0,2],[24,0,2],[24],[24,12,2]],[[],[72,-36,6],[0,-24,6],[],[0,12],[72,-12],[0,-12,6]],[[],[],[72,-24],[72,-36,6],[0,-24,6],[0,-12,6],[0,-12]],[0,1,2,3,4]⟩

theorem c0104_normalized : ready f0104 c0104 := by decide

def c0349 : Diagram :=
  ⟨[1,1,1],[[0,0,1],[1],[1,-1,1],[1,1,1],[1,2,1]],[[0,0,3],[],[0,-3],[3,3,3],[0,3,3],[3,3],[]],[[0,3],[],[0,3,3],[],[3,3],[0,-3],[3,3,3]],[1,2,3,0,4]⟩

theorem c0349_normalized : ready f0349 c0349 := by decide

def c0583 : Diagram :=
  ⟨[1,0,3],[[1,0,3],[1],[1,-3,3],[1,3,3],[0,0,3]],[[],[3,0,9],[],[3,-3],[0,-6],[0,-3,9],[3,3]],[[],[],[3,0,9],[0,6],[3,3],[3,-3],[0,3,9]],[0,1,2,3,4]⟩

theorem c0583_normalized : ready f0583 c0583 := by decide

def c0693 : Diagram :=
  ⟨[3,0,1],[[3,0,1],[0,0,1],[3],[3,-3,1],[3,3,1]],[[],[9,0,3],[],[0,6],[0,-6],[0,3,3],[9,-3]],[[],[],[9,0,3],[0,-3,3],[9,3],[0,-6],[0,6]],[0,1,2,3,4]⟩

theorem c0693_normalized : ready f0693 c0693 := by decide

def c0750 : Diagram :=
  ⟨[24,-12,2],[[24,-12,2],[0,0,2],[24],[24,0,2],[24,12,2]],[[],[72,-36,6],[],[0,-24,6],[0,12],[72,-12],[0,-12]],[[],[],[72,-36,6],[0,12],[72,-24],[0,-12],[0,-12,6]],[0,1,2,3,4]⟩

theorem c0750_normalized : ready f0750 c0750 := by decide

def c1672 : Diagram :=
  ⟨[1,-2,1],[[1,-2,1],[0,0,3],[1,-5,7],[1,1,1],[1,-2,4]],[[],[3,-6,3],[0,6,-6],[0,3,-3],[],[0,3,-3],[3,0,-3]],[[],[],[0,-3,3],[0,-6,6],[3,-6,3],[3,-12,9],[0,-3,3]],[0,1,2,3,4]⟩

theorem c1672_normalized : ready f1672 c1672 := by decide

def c3702 : Diagram :=
  ⟨[9,-6,1],[[9,-6,1],[21,-18,4],[12,-12,3],[3,-3,1],[9,-12,4]],[[],[27,-18,3],[9,-3],[-18,15,-3],[-9,12,-3],[18,-15,3],[]],[[],[],[36,-30,6],[36,-30,6],[18,-15,3],[18,-15,3],[27,-18,3]],[0,1,2,3,4]⟩

theorem c3702_normalized : ready f3702 c3702 := by decide

def c3746 : Diagram :=
  ⟨[1,-2,1],[[7,-5,1],[1,-2,1],[3],[4,-2,1],[1,1,1]],[[],[3,-3],[3,-6,3],[-3,3],[0,-3,3],[3,-3],[]],[[],[6,-9,3],[],[6,-6],[6,-6],[3,-3],[3,-6,3]],[1,0,2,3,4]⟩

theorem c3746_normalized : ready f3746 c3746 := by decide

end Erdos132.ConicGram.Cases
#print axioms Erdos132.ConicGram.Cases.c0001_normalized
#print axioms Erdos132.ConicGram.Cases.c0104_normalized
#print axioms Erdos132.ConicGram.Cases.c0349_normalized
#print axioms Erdos132.ConicGram.Cases.c0583_normalized
#print axioms Erdos132.ConicGram.Cases.c0693_normalized
#print axioms Erdos132.ConicGram.Cases.c0750_normalized
#print axioms Erdos132.ConicGram.Cases.c1672_normalized
#print axioms Erdos132.ConicGram.Cases.c3702_normalized
#print axioms Erdos132.ConicGram.Cases.c3746_normalized
