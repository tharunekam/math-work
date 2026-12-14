import lemmas.E1052Session9a73.Row716.Checkpoints

namespace E1052Session9a73.Row716

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked019 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 20149 53 .ordinary cut 32 root
    path019 (codeAt 608) path020 (codeAt 640) = true := by decide +kernel

theorem transition019 :
    R path019 (codeAt 608) = R path020 (codeAt 640) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 20149 53 .ordinary cut 32 root
    path019 (codeAt 608) path020 (codeAt 640) checked019

end E1052Session9a73.Row716
