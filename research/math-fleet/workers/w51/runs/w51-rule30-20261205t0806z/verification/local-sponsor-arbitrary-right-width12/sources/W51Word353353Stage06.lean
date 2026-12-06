import W51Word353353Data

namespace W51.CausalW51Word353353
open W51.SponsorCausalStrip

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem node6_3 : Span (gate 6) 0 512 := by unfold Span; decide +kernel
private theorem node6_4 : Span (gate 6) 512 512 := by unfold Span; decide +kernel
private theorem node6_2 : Span (gate 6) 0 1024 := join (a := 512) (b := 512) node6_3 node6_4
private theorem node6_6 : Span (gate 6) 1024 512 := by unfold Span; decide +kernel
private theorem node6_7 : Span (gate 6) 1536 512 := by unfold Span; decide +kernel
private theorem node6_5 : Span (gate 6) 1024 1024 := join (a := 512) (b := 512) node6_6 node6_7
private theorem node6_1 : Span (gate 6) 0 2048 := join (a := 1024) (b := 1024) node6_2 node6_5
private theorem node6_10 : Span (gate 6) 2048 512 := by unfold Span; decide +kernel
private theorem node6_11 : Span (gate 6) 2560 512 := by unfold Span; decide +kernel
private theorem node6_9 : Span (gate 6) 2048 1024 := join (a := 512) (b := 512) node6_10 node6_11
private theorem node6_13 : Span (gate 6) 3072 512 := by unfold Span; decide +kernel
private theorem node6_14 : Span (gate 6) 3584 512 := by unfold Span; decide +kernel
private theorem node6_12 : Span (gate 6) 3072 1024 := join (a := 512) (b := 512) node6_13 node6_14
private theorem node6_8 : Span (gate 6) 2048 2048 := join (a := 1024) (b := 1024) node6_9 node6_12
private theorem node6_0 : Span (gate 6) 0 4096 := join (a := 2048) (b := 2048) node6_1 node6_8

theorem checked6 : Span (gate 6) 0 4096 := node6_0

#print axioms checked6
end W51.CausalW51Word353353
