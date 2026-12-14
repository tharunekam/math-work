import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked035 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path035 (codeAt 1120) path036 (codeAt 1152) = true := by decide +kernel

theorem transition035 :
    R path035 (codeAt 1120) = R path036 (codeAt 1152) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path035 (codeAt 1120) path036 (codeAt 1152) checked035

end E1052Session9a73.Row841
