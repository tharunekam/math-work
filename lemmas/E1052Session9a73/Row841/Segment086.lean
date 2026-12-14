import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked086 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path086 (codeAt 2752) path087 (codeAt 2784) = true := by decide +kernel

theorem transition086 :
    R path086 (codeAt 2752) = R path087 (codeAt 2784) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path086 (codeAt 2752) path087 (codeAt 2784) checked086

end E1052Session9a73.Row841
