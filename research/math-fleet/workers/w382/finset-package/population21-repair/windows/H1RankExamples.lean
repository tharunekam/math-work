import H1WindowSplit
namespace OMA.Erdos142P21.Erdos142Interval90.SuffixWindow
open OMA.Erdos142P21.FourTermInterval OMA.Erdos142P21.Erdos142Interval90.PackedLeft
open OMA.Erdos142P21.Erdos142Interval90.WholeRight21
abbrev pool8 := pool 3 484353 8
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem positive8 : 0 < pool8.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem accepted8 : WindowFront.branch pool8 (rules pool8) rightOK 20 435655 22 0 (21-8) (2^pool8.length-1) = true := by decide +kernel
#print axioms accepted8
abbrev pool9 := pool 3 604684 9
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem positive9 : 0 < pool9.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem accepted9 : WindowFront.branch pool9 (rules pool9) rightOK 20 722333 22 0 (21-9) (2^pool9.length-1) = true := by decide +kernel
#print axioms accepted9
abbrev pool10 := pool 3 435905 10
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem positive10 : 0 < pool10.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem accepted10 : WindowFront.branch pool10 (rules pool10) rightOK 20 403676 22 0 (21-10) (2^pool10.length-1) = true := by decide +kernel
#print axioms accepted10
abbrev pool11 := pool 3 845185 11
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem positive11 : 0 < pool11.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem accepted11 : WindowFront.branch pool11 (rules pool11) rightOK 20 936582 22 0 (21-11) (2^pool11.length-1) = true := by decide +kernel
#print axioms accepted11
abbrev pool12 := pool 3 448551 12
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem positive12 : 0 < pool12.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem accepted12 : WindowFront.branch pool12 (rules pool12) rightOK 20 234502 22 0 (21-12) (2^pool12.length-1) = true := by decide +kernel
#print axioms accepted12
abbrev pool13 := pool 3 637020 13
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem positive13 : 0 < pool13.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem accepted13 : WindowFront.branch pool13 (rules pool13) rightOK 20 685056 22 0 (21-13) (2^pool13.length-1) = true := by decide +kernel
#print axioms accepted13
abbrev pool14 := pool 3 945325 14
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem positive14 : 0 < pool14.length := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem accepted14 : WindowFront.branch pool14 (rules pool14) rightOK 20 417824 22 0 (21-14) (2^pool14.length-1) = true := by decide +kernel
#print axioms accepted14
end OMA.Erdos142P21.Erdos142Interval90.SuffixWindow
