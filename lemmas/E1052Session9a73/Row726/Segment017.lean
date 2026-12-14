import lemmas.E1052Session9a73.Row726.Checkpoints

namespace E1052Session9a73.Row726

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked017 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 16693 53 .ordinary cut 32 root
    path017 (codeAt 544) path018 (codeAt 576) = true := by decide +kernel

theorem transition017 :
    R path017 (codeAt 544) = R path018 (codeAt 576) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 16693 53 .ordinary cut 32 root
    path017 (codeAt 544) path018 (codeAt 576) checked017

end E1052Session9a73.Row726
