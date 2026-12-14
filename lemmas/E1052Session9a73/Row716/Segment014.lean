import lemmas.E1052Session9a73.Row716.Checkpoints

namespace E1052Session9a73.Row716

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked014 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 20149 53 .ordinary cut 32 root
    path014 (codeAt 448) path015 (codeAt 480) = true := by decide +kernel

theorem transition014 :
    R path014 (codeAt 448) = R path015 (codeAt 480) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 20149 53 .ordinary cut 32 root
    path014 (codeAt 448) path015 (codeAt 480) checked014

end E1052Session9a73.Row716
