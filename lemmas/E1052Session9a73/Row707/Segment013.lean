import lemmas.E1052Session9a73.Row707.Checkpoints

namespace E1052Session9a73.Row707

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked013 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 14489 53 .ordinary cut 32 root
    path013 (codeAt 416) path014 (codeAt 448) = true := by decide +kernel

theorem transition013 :
    R path013 (codeAt 416) = R path014 (codeAt 448) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 14489 53 .ordinary cut 32 root
    path013 (codeAt 416) path014 (codeAt 448) checked013

end E1052Session9a73.Row707
