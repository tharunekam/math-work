import lemmas.E1052Session9a73.Row716.Checkpoints

namespace E1052Session9a73.Row716

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked007 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 20149 53 .ordinary cut 32 root
    path007 (codeAt 224) path008 (codeAt 256) = true := by decide +kernel

theorem transition007 :
    R path007 (codeAt 224) = R path008 (codeAt 256) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 20149 53 .ordinary cut 32 root
    path007 (codeAt 224) path008 (codeAt 256) checked007

end E1052Session9a73.Row716
