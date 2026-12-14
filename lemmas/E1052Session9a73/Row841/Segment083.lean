import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked083 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path083 (codeAt 2656) path084 (codeAt 2688) = true := by decide +kernel

theorem transition083 :
    R path083 (codeAt 2656) = R path084 (codeAt 2688) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path083 (codeAt 2656) path084 (codeAt 2688) checked083

end E1052Session9a73.Row841
