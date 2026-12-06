import W51Word353353Data

namespace W51.CausalW51Word353353
open W51.SponsorCausalStrip

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem node7_3 : Span (gate 7) 0 512 := by unfold Span; decide +kernel
private theorem node7_4 : Span (gate 7) 512 512 := by unfold Span; decide +kernel
private theorem node7_2 : Span (gate 7) 0 1024 := join (a := 512) (b := 512) node7_3 node7_4
private theorem node7_6 : Span (gate 7) 1024 512 := by unfold Span; decide +kernel
private theorem node7_7 : Span (gate 7) 1536 512 := by unfold Span; decide +kernel
private theorem node7_5 : Span (gate 7) 1024 1024 := join (a := 512) (b := 512) node7_6 node7_7
private theorem node7_1 : Span (gate 7) 0 2048 := join (a := 1024) (b := 1024) node7_2 node7_5
private theorem node7_10 : Span (gate 7) 2048 512 := by unfold Span; decide +kernel
private theorem node7_11 : Span (gate 7) 2560 512 := by unfold Span; decide +kernel
private theorem node7_9 : Span (gate 7) 2048 1024 := join (a := 512) (b := 512) node7_10 node7_11
private theorem node7_13 : Span (gate 7) 3072 512 := by unfold Span; decide +kernel
private theorem node7_14 : Span (gate 7) 3584 512 := by unfold Span; decide +kernel
private theorem node7_12 : Span (gate 7) 3072 1024 := join (a := 512) (b := 512) node7_13 node7_14
private theorem node7_8 : Span (gate 7) 2048 2048 := join (a := 1024) (b := 1024) node7_9 node7_12
private theorem node7_0 : Span (gate 7) 0 4096 := join (a := 2048) (b := 2048) node7_1 node7_8

theorem checked7 : Span (gate 7) 0 4096 := node7_0

#print axioms checked7
end W51.CausalW51Word353353
