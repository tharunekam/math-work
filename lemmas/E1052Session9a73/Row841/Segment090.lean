import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked090 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path090 (codeAt 2880) path091 (codeAt 2912) = true := by decide +kernel

theorem transition090 :
    R path090 (codeAt 2880) = R path091 (codeAt 2912) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path090 (codeAt 2880) path091 (codeAt 2912) checked090

end E1052Session9a73.Row841
