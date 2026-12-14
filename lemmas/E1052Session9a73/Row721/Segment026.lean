import lemmas.E1052Session9a73.Row721.Checkpoints

namespace E1052Session9a73.Row721

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked026 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 16529 53 .sixHoles cut 6 root
    path026 (codeAt 832) path027 (codeAt 838) = true := by decide +kernel

theorem transition026 :
    R path026 (codeAt 832) = R path027 (codeAt 838) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 16529 53 .sixHoles cut 6 root
    path026 (codeAt 832) path027 (codeAt 838) checked026

end E1052Session9a73.Row721
