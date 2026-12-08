import FrontierBlocks
namespace PentominoOrdinaryFrontier

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock272 : block 272=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock273 : block 273=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock274 : block 274=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock275 : block 275=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock276 : block 276=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock277 : block 277=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock278 : block 278=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock279 : block 279=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock280 : block 280=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock281 : block 281=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock282 : block 282=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock283 : block 283=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock284 : block 284=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock285 : block 285=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock286 : block 286=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock287 : block 287=true := by decide +kernel

theorem verifiedPage17 : span 272 16=true := by
  change ((((((((((((((((true && block 272) && block 273) && block 274) && block 275) && block 276) && block 277) && block 278) && block 279) && block 280) && block 281) && block 282) && block 283) && block 284) && block 285) && block 286) && block 287)=true
  simp only [verifiedBlock272,verifiedBlock273,verifiedBlock274,verifiedBlock275,verifiedBlock276,verifiedBlock277,verifiedBlock278,verifiedBlock279,verifiedBlock280,verifiedBlock281,verifiedBlock282,verifiedBlock283,verifiedBlock284,verifiedBlock285,verifiedBlock286,verifiedBlock287,Bool.and_self]

end PentominoOrdinaryFrontier
#print axioms PentominoOrdinaryFrontier.verifiedPage17
