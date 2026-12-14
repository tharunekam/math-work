import lemmas.E1052Session9a73.Row726.Checkpoints

namespace E1052Session9a73.Row726

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked008 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 16693 53 .ordinary cut 32 root
    path008 (codeAt 256) path009 (codeAt 288) = true := by decide +kernel

theorem transition008 :
    R path008 (codeAt 256) = R path009 (codeAt 288) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 16693 53 .ordinary cut 32 root
    path008 (codeAt 256) path009 (codeAt 288) checked008

end E1052Session9a73.Row726
