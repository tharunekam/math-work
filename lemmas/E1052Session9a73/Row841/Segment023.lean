import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked023 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path023 (codeAt 736) path024 (codeAt 768) = true := by decide +kernel

theorem transition023 :
    R path023 (codeAt 736) = R path024 (codeAt 768) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path023 (codeAt 736) path024 (codeAt 768) checked023

end E1052Session9a73.Row841
