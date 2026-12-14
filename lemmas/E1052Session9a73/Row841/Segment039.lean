import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked039 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path039 (codeAt 1248) path040 (codeAt 1280) = true := by decide +kernel

theorem transition039 :
    R path039 (codeAt 1248) = R path040 (codeAt 1280) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path039 (codeAt 1248) path040 (codeAt 1280) checked039

end E1052Session9a73.Row841
