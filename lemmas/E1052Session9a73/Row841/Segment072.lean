import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked072 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path072 (codeAt 2304) path073 (codeAt 2336) = true := by decide +kernel

theorem transition072 :
    R path072 (codeAt 2304) = R path073 (codeAt 2336) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path072 (codeAt 2304) path073 (codeAt 2336) checked072

end E1052Session9a73.Row841
