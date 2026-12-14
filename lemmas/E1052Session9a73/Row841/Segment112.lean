import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked112 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path112 (codeAt 3584) path113 (codeAt 3616) = true := by decide +kernel

theorem transition112 :
    R path112 (codeAt 3584) = R path113 (codeAt 3616) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path112 (codeAt 3584) path113 (codeAt 3616) checked112

end E1052Session9a73.Row841
