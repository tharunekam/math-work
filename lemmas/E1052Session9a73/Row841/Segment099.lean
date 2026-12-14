import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked099 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path099 (codeAt 3168) path100 (codeAt 3200) = true := by decide +kernel

theorem transition099 :
    R path099 (codeAt 3168) = R path100 (codeAt 3200) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path099 (codeAt 3168) path100 (codeAt 3200) checked099

end E1052Session9a73.Row841
