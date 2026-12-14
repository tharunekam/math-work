import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked097 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path097 (codeAt 3104) path098 (codeAt 3136) = true := by decide +kernel

theorem transition097 :
    R path097 (codeAt 3104) = R path098 (codeAt 3136) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path097 (codeAt 3104) path098 (codeAt 3136) checked097

end E1052Session9a73.Row841
