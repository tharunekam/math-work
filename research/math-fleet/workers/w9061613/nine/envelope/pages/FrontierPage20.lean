import FrontierBlocks
namespace PentominoOrdinaryFrontier

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock320 : block 320=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock321 : block 321=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock322 : block 322=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock323 : block 323=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock324 : block 324=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock325 : block 325=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock326 : block 326=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock327 : block 327=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock328 : block 328=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock329 : block 329=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock330 : block 330=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock331 : block 331=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock332 : block 332=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock333 : block 333=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock334 : block 334=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verifiedBlock335 : block 335=true := by decide +kernel

theorem verifiedPage20 : span 320 16=true := by
  change ((((((((((((((((true && block 320) && block 321) && block 322) && block 323) && block 324) && block 325) && block 326) && block 327) && block 328) && block 329) && block 330) && block 331) && block 332) && block 333) && block 334) && block 335)=true
  simp only [verifiedBlock320,verifiedBlock321,verifiedBlock322,verifiedBlock323,verifiedBlock324,verifiedBlock325,verifiedBlock326,verifiedBlock327,verifiedBlock328,verifiedBlock329,verifiedBlock330,verifiedBlock331,verifiedBlock332,verifiedBlock333,verifiedBlock334,verifiedBlock335,Bool.and_self]

end PentominoOrdinaryFrontier
#print axioms PentominoOrdinaryFrontier.verifiedPage20
