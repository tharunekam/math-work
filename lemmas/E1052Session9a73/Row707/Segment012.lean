import lemmas.E1052Session9a73.Row707.Checkpoints

namespace E1052Session9a73.Row707

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked012 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 14489 53 .ordinary cut 32 root
    path012 (codeAt 384) path013 (codeAt 416) = true := by decide +kernel

theorem transition012 :
    R path012 (codeAt 384) = R path013 (codeAt 416) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 14489 53 .ordinary cut 32 root
    path012 (codeAt 384) path013 (codeAt 416) checked012

end E1052Session9a73.Row707
