import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked061 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path061 (codeAt 1952) path062 (codeAt 1984) = true := by decide +kernel

theorem transition061 :
    R path061 (codeAt 1952) = R path062 (codeAt 1984) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path061 (codeAt 1952) path062 (codeAt 1984) checked061

end E1052Session9a73.Row841
