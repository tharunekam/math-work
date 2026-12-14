import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked081 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path081 (codeAt 2592) path082 (codeAt 2624) = true := by decide +kernel

theorem transition081 :
    R path081 (codeAt 2592) = R path082 (codeAt 2624) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path081 (codeAt 2592) path082 (codeAt 2624) checked081

end E1052Session9a73.Row841
