import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked085 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path085 (codeAt 2720) path086 (codeAt 2752) = true := by decide +kernel

theorem transition085 :
    R path085 (codeAt 2720) = R path086 (codeAt 2752) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path085 (codeAt 2720) path086 (codeAt 2752) checked085

end E1052Session9a73.Row841
