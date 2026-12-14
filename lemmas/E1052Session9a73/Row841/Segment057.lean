import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked057 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path057 (codeAt 1824) path058 (codeAt 1856) = true := by decide +kernel

theorem transition057 :
    R path057 (codeAt 1824) = R path058 (codeAt 1856) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path057 (codeAt 1824) path058 (codeAt 1856) checked057

end E1052Session9a73.Row841
