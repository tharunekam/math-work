import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked100 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path100 (codeAt 3200) path101 (codeAt 3232) = true := by decide +kernel

theorem transition100 :
    R path100 (codeAt 3200) = R path101 (codeAt 3232) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path100 (codeAt 3200) path101 (codeAt 3232) checked100

end E1052Session9a73.Row841
