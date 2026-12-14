import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked033 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path033 (codeAt 1056) path034 (codeAt 1088) = true := by decide +kernel

theorem transition033 :
    R path033 (codeAt 1056) = R path034 (codeAt 1088) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path033 (codeAt 1056) path034 (codeAt 1088) checked033

end E1052Session9a73.Row841
