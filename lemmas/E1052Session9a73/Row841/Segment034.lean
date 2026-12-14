import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked034 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path034 (codeAt 1088) path035 (codeAt 1120) = true := by decide +kernel

theorem transition034 :
    R path034 (codeAt 1088) = R path035 (codeAt 1120) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path034 (codeAt 1088) path035 (codeAt 1120) checked034

end E1052Session9a73.Row841
