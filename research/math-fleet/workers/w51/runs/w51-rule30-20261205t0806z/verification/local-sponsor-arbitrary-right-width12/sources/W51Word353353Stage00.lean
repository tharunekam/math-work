import W51Word353353Data

namespace W51.CausalW51Word353353
open W51.SponsorCausalStrip

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem node0_3 : Span (gate 0) 0 512 := by unfold Span; decide +kernel
private theorem node0_4 : Span (gate 0) 512 512 := by unfold Span; decide +kernel
private theorem node0_2 : Span (gate 0) 0 1024 := join (a := 512) (b := 512) node0_3 node0_4
private theorem node0_6 : Span (gate 0) 1024 512 := by unfold Span; decide +kernel
private theorem node0_7 : Span (gate 0) 1536 512 := by unfold Span; decide +kernel
private theorem node0_5 : Span (gate 0) 1024 1024 := join (a := 512) (b := 512) node0_6 node0_7
private theorem node0_1 : Span (gate 0) 0 2048 := join (a := 1024) (b := 1024) node0_2 node0_5
private theorem node0_10 : Span (gate 0) 2048 512 := by unfold Span; decide +kernel
private theorem node0_11 : Span (gate 0) 2560 512 := by unfold Span; decide +kernel
private theorem node0_9 : Span (gate 0) 2048 1024 := join (a := 512) (b := 512) node0_10 node0_11
private theorem node0_13 : Span (gate 0) 3072 512 := by unfold Span; decide +kernel
private theorem node0_14 : Span (gate 0) 3584 512 := by unfold Span; decide +kernel
private theorem node0_12 : Span (gate 0) 3072 1024 := join (a := 512) (b := 512) node0_13 node0_14
private theorem node0_8 : Span (gate 0) 2048 2048 := join (a := 1024) (b := 1024) node0_9 node0_12
private theorem node0_0 : Span (gate 0) 0 4096 := join (a := 2048) (b := 2048) node0_1 node0_8

theorem checked0 : Span (gate 0) 0 4096 := node0_0

#print axioms checked0
end W51.CausalW51Word353353
