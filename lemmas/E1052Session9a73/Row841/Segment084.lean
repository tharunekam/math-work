import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked084 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path084 (codeAt 2688) path085 (codeAt 2720) = true := by decide +kernel

theorem transition084 :
    R path084 (codeAt 2688) = R path085 (codeAt 2720) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path084 (codeAt 2688) path085 (codeAt 2720) checked084

end E1052Session9a73.Row841
