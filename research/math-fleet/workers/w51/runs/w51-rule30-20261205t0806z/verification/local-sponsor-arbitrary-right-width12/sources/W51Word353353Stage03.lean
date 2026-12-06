import W51Word353353Data

namespace W51.CausalW51Word353353
open W51.SponsorCausalStrip

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem node3_3 : Span (gate 3) 0 512 := by unfold Span; decide +kernel
private theorem node3_4 : Span (gate 3) 512 512 := by unfold Span; decide +kernel
private theorem node3_2 : Span (gate 3) 0 1024 := join (a := 512) (b := 512) node3_3 node3_4
private theorem node3_6 : Span (gate 3) 1024 512 := by unfold Span; decide +kernel
private theorem node3_7 : Span (gate 3) 1536 512 := by unfold Span; decide +kernel
private theorem node3_5 : Span (gate 3) 1024 1024 := join (a := 512) (b := 512) node3_6 node3_7
private theorem node3_1 : Span (gate 3) 0 2048 := join (a := 1024) (b := 1024) node3_2 node3_5
private theorem node3_10 : Span (gate 3) 2048 512 := by unfold Span; decide +kernel
private theorem node3_11 : Span (gate 3) 2560 512 := by unfold Span; decide +kernel
private theorem node3_9 : Span (gate 3) 2048 1024 := join (a := 512) (b := 512) node3_10 node3_11
private theorem node3_13 : Span (gate 3) 3072 512 := by unfold Span; decide +kernel
private theorem node3_14 : Span (gate 3) 3584 512 := by unfold Span; decide +kernel
private theorem node3_12 : Span (gate 3) 3072 1024 := join (a := 512) (b := 512) node3_13 node3_14
private theorem node3_8 : Span (gate 3) 2048 2048 := join (a := 1024) (b := 1024) node3_9 node3_12
private theorem node3_0 : Span (gate 3) 0 4096 := join (a := 2048) (b := 2048) node3_1 node3_8

theorem checked3 : Span (gate 3) 0 4096 := node3_0

#print axioms checked3
end W51.CausalW51Word353353
