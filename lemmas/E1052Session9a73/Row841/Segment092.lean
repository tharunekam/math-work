import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked092 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path092 (codeAt 2944) path093 (codeAt 2976) = true := by decide +kernel

theorem transition092 :
    R path092 (codeAt 2944) = R path093 (codeAt 2976) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path092 (codeAt 2944) path093 (codeAt 2976) checked092

end E1052Session9a73.Row841
