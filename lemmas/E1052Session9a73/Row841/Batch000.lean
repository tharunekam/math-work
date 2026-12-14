import lemmas.E1052Session9a73.Row841.Checkpoints

namespace E1052Session9a73.Row841

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked001 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path001 (codeAt 32) path002 (codeAt 64) = true := by decide +kernel

theorem transition001 :
    R path001 (codeAt 32) = R path002 (codeAt 64) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path001 (codeAt 32) path002 (codeAt 64) checked001

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked002 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path002 (codeAt 64) path003 (codeAt 96) = true := by decide +kernel

theorem transition002 :
    R path002 (codeAt 64) = R path003 (codeAt 96) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path002 (codeAt 64) path003 (codeAt 96) checked002

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked003 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path003 (codeAt 96) path004 (codeAt 128) = true := by decide +kernel

theorem transition003 :
    R path003 (codeAt 96) = R path004 (codeAt 128) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path003 (codeAt 96) path004 (codeAt 128) checked003

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked004 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path004 (codeAt 128) path005 (codeAt 160) = true := by decide +kernel

theorem transition004 :
    R path004 (codeAt 128) = R path005 (codeAt 160) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path004 (codeAt 128) path005 (codeAt 160) checked004

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked005 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path005 (codeAt 160) path006 (codeAt 192) = true := by decide +kernel

theorem transition005 :
    R path005 (codeAt 160) = R path006 (codeAt 192) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path005 (codeAt 160) path006 (codeAt 192) checked005

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked006 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path006 (codeAt 192) path007 (codeAt 224) = true := by decide +kernel

theorem transition006 :
    R path006 (codeAt 192) = R path007 (codeAt 224) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path006 (codeAt 192) path007 (codeAt 224) checked006

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked007 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path007 (codeAt 224) path008 (codeAt 256) = true := by decide +kernel

theorem transition007 :
    R path007 (codeAt 224) = R path008 (codeAt 256) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path007 (codeAt 224) path008 (codeAt 256) checked007

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked008 :
  checkCachedFrontierSegment WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path008 (codeAt 256) path009 (codeAt 288) = true := by decide +kernel

theorem transition008 :
    R path008 (codeAt 256) = R path009 (codeAt 288) :=
  checkCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter 10321 53 .sixHoles cut 32 root
    path008 (codeAt 256) path009 (codeAt 288) checked008

end E1052Session9a73.Row841
