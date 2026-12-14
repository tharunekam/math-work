import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked058 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path058 (codeAt 1856) path059 (codeAt 1888) = true := by decide +kernel

theorem transition058 :
    R path058 (codeAt 1856) = R path059 (codeAt 1888) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path058 (codeAt 1856) path059 (codeAt 1888) checked058

end E1052Session9a73.Row841
