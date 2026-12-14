import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked079 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path079 (codeAt 2528) path080 (codeAt 2560) = true := by decide +kernel

theorem transition079 :
    R path079 (codeAt 2528) = R path080 (codeAt 2560) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path079 (codeAt 2528) path080 (codeAt 2560) checked079

end E1052Session9a73.Row841
