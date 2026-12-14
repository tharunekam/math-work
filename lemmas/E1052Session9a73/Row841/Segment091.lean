import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked091 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path091 (codeAt 2912) path092 (codeAt 2944) = true := by decide +kernel

theorem transition091 :
    R path091 (codeAt 2912) = R path092 (codeAt 2944) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path091 (codeAt 2912) path092 (codeAt 2944) checked091

end E1052Session9a73.Row841
