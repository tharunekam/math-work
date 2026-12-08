import PhysicalConicCoordinatePackets
import ConicObserverDecisionTree

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Erdos132.ConicForest.F0001A000
open Erdos132.ConicReduction
open Erdos132.ConicForest

private def r17 : Reduction := ⟨[-27,-54,-81,-54,-27],-27,[⟨[1,1,1],0,[3]⟩,⟨[1,1,1],0,[3]⟩],[],[1]⟩
private def r18 : Reduction := ⟨[0,0,-81,-81,-81],-81,[⟨[1,1,1],0,[3]⟩,⟨[0,0,1],2,[3]⟩],[],[1]⟩
private def r20 : Reduction := ⟨[-81,-81,-81],-81,[⟨[1,1,1],0,[3]⟩],[],[1]⟩
private def r21 : Reduction := ⟨[-81,-243,-324,-243,-81],-81,[⟨[1,1,1],0,[3]⟩,⟨[1,2,1],4,[3]⟩],[],[1]⟩
private def r23 : Reduction := ⟨[-81,-162,-243,-162,-81],-81,[⟨[1,1,1],0,[3]⟩,⟨[1,1,1],0,[3]⟩],[],[1]⟩
private def r24 : Reduction := ⟨[27,54,0,-27,-54],-27,[⟨[1,1,1],0,[3]⟩,⟨[-1,-1,2],6,[1]⟩],[],[1]⟩
private def r25 : Reduction := ⟨[-54,-27,0,54,27],27,[⟨[1,1,1],0,[3]⟩,⟨[-1,1],6,[1,2]⟩,⟨[2,1],7,[1,-1]⟩],[],[1]⟩
private def r30 : Reduction := ⟨[-54,-189,-243,-189,-54],-27,[⟨[1,1,1],0,[3]⟩,⟨[1,2],6,[-1,1]⟩,⟨[2,1],7,[1,-1]⟩],[],[1]⟩
private def r31 : Reduction := ⟨[-54,-108,-162,-108,-54],-54,[⟨[1,1,1],0,[3]⟩,⟨[1,1,1],0,[3]⟩],[],[1]⟩
private def r32 : Reduction := ⟨[729,2187,4374,5103,4374,2187,729],729,[⟨[1,1,1],0,[3]⟩,⟨[1,1,1],0,[3]⟩,⟨[1,1,1],0,[3]⟩],[],[1]⟩

def packet : ChartClaim :=
  ⟨0,0,0,[0,2,3,4],⟨none,none,[]⟩,(.split [([⟨(some r17),none,[1]⟩],.reject),([⟨(some r18),none,[1]⟩],.reject),([⟨(some r20),none,[1]⟩],.reject),([⟨(some r21),none,[1]⟩],.reject),([⟨(some r23),none,[1]⟩],.reject),([⟨none,none,[]⟩],(.split [([⟨none,none,[]⟩,⟨none,none,[]⟩],(.split [([⟨none,none,[]⟩,⟨none,none,[]⟩,⟨none,none,[]⟩],(.split [([⟨none,none,[]⟩,⟨none,none,[]⟩,⟨none,none,[]⟩,⟨none,none,[]⟩],.keep),([⟨(some r24),none,[1]⟩],.reject),([⟨(some r25),none,[1]⟩],.reject),([⟨(some r30),none,[1]⟩],.reject),([⟨(some r31),none,[1]⟩],.reject),([⟨none,none,[]⟩,⟨(some r32),none,[1]⟩],.reject)])),([⟨(some r24),none,[1]⟩],.reject),([⟨(some r25),none,[1]⟩],.reject),([⟨(some r30),none,[1]⟩],.reject),([⟨(some r31),none,[1]⟩],.reject),([⟨none,none,[]⟩,⟨(some r32),none,[1]⟩],.reject)])),([⟨(some r24),none,[1]⟩],.reject),([⟨(some r25),none,[1]⟩],.reject),([⟨(some r30),none,[1]⟩],.reject),([⟨(some r31),none,[1]⟩],.reject),([⟨none,none,[]⟩,⟨(some r32),none,[1]⟩],.reject)]))]),[(5,[])]⟩

theorem checked : chartGrade Erdos132.ConicGram.Cases.f0001 Erdos132.ConicGram.Cases.c0001 packet=true := by decide

end Erdos132.ConicForest.F0001A000
#print axioms Erdos132.ConicForest.F0001A000.checked
