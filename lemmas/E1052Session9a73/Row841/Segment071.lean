import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked071 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path071 (codeAt 2272) path072 (codeAt 2304) = true := by decide +kernel

theorem transition071 :
    R path071 (codeAt 2272) = R path072 (codeAt 2304) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path071 (codeAt 2272) path072 (codeAt 2304) checked071

end E1052Session9a73.Row841
