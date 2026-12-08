import FrontierBlocks
namespace PentominoOrdinaryFrontier

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock480 : block 480=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock481 : block 481=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock482 : block 482=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock483 : block 483=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock484 : block 484=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock485 : block 485=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock486 : block 486=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock487 : block 487=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock488 : block 488=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock489 : block 489=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock490 : block 490=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock491 : block 491=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock492 : block 492=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock493 : block 493=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock494 : block 494=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock495 : block 495=true := by decide +kernel

theorem verifiedPage30 : span 480 16=true := by
  change ((((((((((((((((true && block 480) && block 481) && block 482) && block 483) && block 484) && block 485) && block 486) && block 487) && block 488) && block 489) && block 490) && block 491) && block 492) && block 493) && block 494) && block 495)=true
  simp only [verifiedBlock480,verifiedBlock481,verifiedBlock482,verifiedBlock483,verifiedBlock484,verifiedBlock485,verifiedBlock486,verifiedBlock487,verifiedBlock488,verifiedBlock489,verifiedBlock490,verifiedBlock491,verifiedBlock492,verifiedBlock493,verifiedBlock494,verifiedBlock495,Bool.and_self]

end PentominoOrdinaryFrontier
#print axioms PentominoOrdinaryFrontier.verifiedPage30
