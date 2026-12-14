import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked052 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path052 (codeAt 1664) path053 (codeAt 1696) = true := by decide +kernel

theorem transition052 :
    R path052 (codeAt 1664) = R path053 (codeAt 1696) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path052 (codeAt 1664) path053 (codeAt 1696) checked052

end E1052Session9a73.Row841
