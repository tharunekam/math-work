import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked080 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path080 (codeAt 2560) path081 (codeAt 2592) = true := by decide +kernel

theorem transition080 :
    R path080 (codeAt 2560) = R path081 (codeAt 2592) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path080 (codeAt 2560) path081 (codeAt 2592) checked080

end E1052Session9a73.Row841
