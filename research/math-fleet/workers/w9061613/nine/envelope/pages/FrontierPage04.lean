import FrontierBlocks
namespace PentominoOrdinaryFrontier

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock64 : block 64=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock65 : block 65=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock66 : block 66=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock67 : block 67=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock68 : block 68=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock69 : block 69=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock70 : block 70=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock71 : block 71=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock72 : block 72=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock73 : block 73=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock74 : block 74=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock75 : block 75=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock76 : block 76=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock77 : block 77=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock78 : block 78=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock79 : block 79=true := by decide +kernel

theorem verifiedPage4 : span 64 16=true := by
  change ((((((((((((((((true && block 64) && block 65) && block 66) && block 67) && block 68) && block 69) && block 70) && block 71) && block 72) && block 73) && block 74) && block 75) && block 76) && block 77) && block 78) && block 79)=true
  simp only [verifiedBlock64,verifiedBlock65,verifiedBlock66,verifiedBlock67,verifiedBlock68,verifiedBlock69,verifiedBlock70,verifiedBlock71,verifiedBlock72,verifiedBlock73,verifiedBlock74,verifiedBlock75,verifiedBlock76,verifiedBlock77,verifiedBlock78,verifiedBlock79,Bool.and_self]

end PentominoOrdinaryFrontier
#print axioms PentominoOrdinaryFrontier.verifiedPage4
