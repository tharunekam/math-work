import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked055 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path055 (codeAt 1760) path056 (codeAt 1792) = true := by decide +kernel

theorem transition055 :
    R path055 (codeAt 1760) = R path056 (codeAt 1792) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path055 (codeAt 1760) path056 (codeAt 1792) checked055

end E1052Session9a73.Row841
