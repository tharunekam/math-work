import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked030 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path030 (codeAt 960) path031 (codeAt 992) = true := by decide +kernel

theorem transition030 :
    R path030 (codeAt 960) = R path031 (codeAt 992) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path030 (codeAt 960) path031 (codeAt 992) checked030

end E1052Session9a73.Row841
