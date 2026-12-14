import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked082 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path082 (codeAt 2624) path083 (codeAt 2656) = true := by decide +kernel

theorem transition082 :
    R path082 (codeAt 2624) = R path083 (codeAt 2656) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path082 (codeAt 2624) path083 (codeAt 2656) checked082

end E1052Session9a73.Row841
