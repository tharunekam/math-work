import W51Word353353Data

namespace W51.CausalW51Word353353
open W51.SponsorCausalStrip

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem node1_3 : Span (gate 1) 0 512 := by unfold Span; decide +kernel
private theorem node1_4 : Span (gate 1) 512 512 := by unfold Span; decide +kernel
private theorem node1_2 : Span (gate 1) 0 1024 := join (a := 512) (b := 512) node1_3 node1_4
private theorem node1_6 : Span (gate 1) 1024 512 := by unfold Span; decide +kernel
private theorem node1_7 : Span (gate 1) 1536 512 := by unfold Span; decide +kernel
private theorem node1_5 : Span (gate 1) 1024 1024 := join (a := 512) (b := 512) node1_6 node1_7
private theorem node1_1 : Span (gate 1) 0 2048 := join (a := 1024) (b := 1024) node1_2 node1_5
private theorem node1_10 : Span (gate 1) 2048 512 := by unfold Span; decide +kernel
private theorem node1_11 : Span (gate 1) 2560 512 := by unfold Span; decide +kernel
private theorem node1_9 : Span (gate 1) 2048 1024 := join (a := 512) (b := 512) node1_10 node1_11
private theorem node1_13 : Span (gate 1) 3072 512 := by unfold Span; decide +kernel
private theorem node1_14 : Span (gate 1) 3584 512 := by unfold Span; decide +kernel
private theorem node1_12 : Span (gate 1) 3072 1024 := join (a := 512) (b := 512) node1_13 node1_14
private theorem node1_8 : Span (gate 1) 2048 2048 := join (a := 1024) (b := 1024) node1_9 node1_12
private theorem node1_0 : Span (gate 1) 0 4096 := join (a := 2048) (b := 2048) node1_1 node1_8

theorem checked1 : Span (gate 1) 0 4096 := node1_0

#print axioms checked1
end W51.CausalW51Word353353
