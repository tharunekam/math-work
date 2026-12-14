import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked073 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path073 (codeAt 2336) path074 (codeAt 2368) = true := by decide +kernel

theorem transition073 :
    R path073 (codeAt 2336) = R path074 (codeAt 2368) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path073 (codeAt 2336) path074 (codeAt 2368) checked073

end E1052Session9a73.Row841
