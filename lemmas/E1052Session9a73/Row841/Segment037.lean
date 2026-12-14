import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked037 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path037 (codeAt 1184) path038 (codeAt 1216) = true := by decide +kernel

theorem transition037 :
    R path037 (codeAt 1184) = R path038 (codeAt 1216) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path037 (codeAt 1184) path038 (codeAt 1216) checked037

end E1052Session9a73.Row841
