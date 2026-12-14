import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked070 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path070 (codeAt 2240) path071 (codeAt 2272) = true := by decide +kernel

theorem transition070 :
    R path070 (codeAt 2240) = R path071 (codeAt 2272) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path070 (codeAt 2240) path071 (codeAt 2272) checked070

end E1052Session9a73.Row841
