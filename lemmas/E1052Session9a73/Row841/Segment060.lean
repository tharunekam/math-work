import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked060 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path060 (codeAt 1920) path061 (codeAt 1952) = true := by decide +kernel

theorem transition060 :
    R path060 (codeAt 1920) = R path061 (codeAt 1952) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path060 (codeAt 1920) path061 (codeAt 1952) checked060

end E1052Session9a73.Row841
