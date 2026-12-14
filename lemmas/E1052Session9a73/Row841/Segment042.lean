import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked042 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path042 (codeAt 1344) path043 (codeAt 1376) = true := by decide +kernel

theorem transition042 :
    R path042 (codeAt 1344) = R path043 (codeAt 1376) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path042 (codeAt 1344) path043 (codeAt 1376) checked042

end E1052Session9a73.Row841
