import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked106 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path106 (codeAt 3392) path107 (codeAt 3424) = true := by decide +kernel

theorem transition106 :
    R path106 (codeAt 3392) = R path107 (codeAt 3424) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path106 (codeAt 3392) path107 (codeAt 3424) checked106

end E1052Session9a73.Row841
