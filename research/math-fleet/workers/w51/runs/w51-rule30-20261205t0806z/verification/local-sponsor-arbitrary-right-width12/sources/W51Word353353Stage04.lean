import W51Word353353Data

namespace W51.CausalW51Word353353
open W51.SponsorCausalStrip

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem node4_3 : Span (gate 4) 0 512 := by unfold Span; decide +kernel
private theorem node4_4 : Span (gate 4) 512 512 := by unfold Span; decide +kernel
private theorem node4_2 : Span (gate 4) 0 1024 := join (a := 512) (b := 512) node4_3 node4_4
private theorem node4_6 : Span (gate 4) 1024 512 := by unfold Span; decide +kernel
private theorem node4_7 : Span (gate 4) 1536 512 := by unfold Span; decide +kernel
private theorem node4_5 : Span (gate 4) 1024 1024 := join (a := 512) (b := 512) node4_6 node4_7
private theorem node4_1 : Span (gate 4) 0 2048 := join (a := 1024) (b := 1024) node4_2 node4_5
private theorem node4_10 : Span (gate 4) 2048 512 := by unfold Span; decide +kernel
private theorem node4_11 : Span (gate 4) 2560 512 := by unfold Span; decide +kernel
private theorem node4_9 : Span (gate 4) 2048 1024 := join (a := 512) (b := 512) node4_10 node4_11
private theorem node4_13 : Span (gate 4) 3072 512 := by unfold Span; decide +kernel
private theorem node4_14 : Span (gate 4) 3584 512 := by unfold Span; decide +kernel
private theorem node4_12 : Span (gate 4) 3072 1024 := join (a := 512) (b := 512) node4_13 node4_14
private theorem node4_8 : Span (gate 4) 2048 2048 := join (a := 1024) (b := 1024) node4_9 node4_12
private theorem node4_0 : Span (gate 4) 0 4096 := join (a := 2048) (b := 2048) node4_1 node4_8

theorem checked4 : Span (gate 4) 0 4096 := node4_0

#print axioms checked4
end W51.CausalW51Word353353
