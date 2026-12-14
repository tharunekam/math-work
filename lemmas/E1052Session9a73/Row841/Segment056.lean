import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked056 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path056 (codeAt 1792) path057 (codeAt 1824) = true := by decide +kernel

theorem transition056 :
    R path056 (codeAt 1792) = R path057 (codeAt 1824) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path056 (codeAt 1792) path057 (codeAt 1824) checked056

end E1052Session9a73.Row841
