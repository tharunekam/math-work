import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked115 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path115 (codeAt 3680) path116 (codeAt 3712) = true := by decide +kernel

theorem transition115 :
    R path115 (codeAt 3680) = R path116 (codeAt 3712) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path115 (codeAt 3680) path116 (codeAt 3712) checked115

end E1052Session9a73.Row841
