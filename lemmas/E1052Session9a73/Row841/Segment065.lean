import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked065 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path065 (codeAt 2080) path066 (codeAt 2112) = true := by decide +kernel

theorem transition065 :
    R path065 (codeAt 2080) = R path066 (codeAt 2112) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path065 (codeAt 2080) path066 (codeAt 2112) checked065

end E1052Session9a73.Row841
