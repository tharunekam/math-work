import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked089 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path089 (codeAt 2848) path090 (codeAt 2880) = true := by decide +kernel

theorem transition089 :
    R path089 (codeAt 2848) = R path090 (codeAt 2880) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path089 (codeAt 2848) path090 (codeAt 2880) checked089

end E1052Session9a73.Row841
