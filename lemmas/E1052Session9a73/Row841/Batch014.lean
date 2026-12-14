import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked114 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path114 (codeAt 3648) path115 (codeAt 3680) = true := by decide +kernel

theorem transition114 :
    R path114 (codeAt 3648) = R path115 (codeAt 3680) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path114 (codeAt 3648) path115 (codeAt 3680) checked114

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked115 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path115 (codeAt 3680) path116 (codeAt 3712) = true := by decide +kernel

theorem transition115 :
    R path115 (codeAt 3680) = R path116 (codeAt 3712) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path115 (codeAt 3680) path116 (codeAt 3712) checked115

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked116 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path116 (codeAt 3712) path117 (codeAt 3744) = true := by decide +kernel

theorem transition116 :
    R path116 (codeAt 3712) = R path117 (codeAt 3744) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path116 (codeAt 3712) path117 (codeAt 3744) checked116

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked117 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path117 (codeAt 3744) path118 (codeAt 3776) = true := by decide +kernel

theorem transition117 :
    R path117 (codeAt 3744) = R path118 (codeAt 3776) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path117 (codeAt 3744) path118 (codeAt 3776) checked117

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked118 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path118 (codeAt 3776) path119 (codeAt 3808) = true := by decide +kernel

theorem transition118 :
    R path118 (codeAt 3776) = R path119 (codeAt 3808) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path118 (codeAt 3776) path119 (codeAt 3808) checked118

end E1052Session9a73.Row841
