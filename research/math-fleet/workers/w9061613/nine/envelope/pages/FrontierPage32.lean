import FrontierBlocks
namespace PentominoOrdinaryFrontier

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock512 : block 512=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock513 : block 513=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock514 : block 514=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock515 : block 515=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock516 : block 516=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock517 : block 517=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock518 : block 518=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock519 : block 519=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock520 : block 520=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock521 : block 521=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock522 : block 522=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock523 : block 523=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock524 : block 524=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock525 : block 525=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock526 : block 526=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock527 : block 527=true := by decide +kernel

theorem verifiedPage32 : span 512 16=true := by
  change ((((((((((((((((true && block 512) && block 513) && block 514) && block 515) && block 516) && block 517) && block 518) && block 519) && block 520) && block 521) && block 522) && block 523) && block 524) && block 525) && block 526) && block 527)=true
  simp only [verifiedBlock512,verifiedBlock513,verifiedBlock514,verifiedBlock515,verifiedBlock516,verifiedBlock517,verifiedBlock518,verifiedBlock519,verifiedBlock520,verifiedBlock521,verifiedBlock522,verifiedBlock523,verifiedBlock524,verifiedBlock525,verifiedBlock526,verifiedBlock527,Bool.and_self]

end PentominoOrdinaryFrontier
#print axioms PentominoOrdinaryFrontier.verifiedPage32
