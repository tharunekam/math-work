import W51Word353353Data

namespace W51.CausalW51Word353353
open W51.SponsorCausalStrip

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem node2_3 : Span (gate 2) 0 512 := by unfold Span; decide +kernel
private theorem node2_4 : Span (gate 2) 512 512 := by unfold Span; decide +kernel
private theorem node2_2 : Span (gate 2) 0 1024 := join (a := 512) (b := 512) node2_3 node2_4
private theorem node2_6 : Span (gate 2) 1024 512 := by unfold Span; decide +kernel
private theorem node2_7 : Span (gate 2) 1536 512 := by unfold Span; decide +kernel
private theorem node2_5 : Span (gate 2) 1024 1024 := join (a := 512) (b := 512) node2_6 node2_7
private theorem node2_1 : Span (gate 2) 0 2048 := join (a := 1024) (b := 1024) node2_2 node2_5
private theorem node2_10 : Span (gate 2) 2048 512 := by unfold Span; decide +kernel
private theorem node2_11 : Span (gate 2) 2560 512 := by unfold Span; decide +kernel
private theorem node2_9 : Span (gate 2) 2048 1024 := join (a := 512) (b := 512) node2_10 node2_11
private theorem node2_13 : Span (gate 2) 3072 512 := by unfold Span; decide +kernel
private theorem node2_14 : Span (gate 2) 3584 512 := by unfold Span; decide +kernel
private theorem node2_12 : Span (gate 2) 3072 1024 := join (a := 512) (b := 512) node2_13 node2_14
private theorem node2_8 : Span (gate 2) 2048 2048 := join (a := 1024) (b := 1024) node2_9 node2_12
private theorem node2_0 : Span (gate 2) 0 4096 := join (a := 2048) (b := 2048) node2_1 node2_8

theorem checked2 : Span (gate 2) 0 4096 := node2_0

#print axioms checked2
end W51.CausalW51Word353353
