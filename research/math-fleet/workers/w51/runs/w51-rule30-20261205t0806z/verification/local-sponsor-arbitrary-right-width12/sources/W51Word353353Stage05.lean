import W51Word353353Data

namespace W51.CausalW51Word353353
open W51.SponsorCausalStrip

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem node5_3 : Span (gate 5) 0 512 := by unfold Span; decide +kernel
private theorem node5_4 : Span (gate 5) 512 512 := by unfold Span; decide +kernel
private theorem node5_2 : Span (gate 5) 0 1024 := join (a := 512) (b := 512) node5_3 node5_4
private theorem node5_6 : Span (gate 5) 1024 512 := by unfold Span; decide +kernel
private theorem node5_7 : Span (gate 5) 1536 512 := by unfold Span; decide +kernel
private theorem node5_5 : Span (gate 5) 1024 1024 := join (a := 512) (b := 512) node5_6 node5_7
private theorem node5_1 : Span (gate 5) 0 2048 := join (a := 1024) (b := 1024) node5_2 node5_5
private theorem node5_10 : Span (gate 5) 2048 512 := by unfold Span; decide +kernel
private theorem node5_11 : Span (gate 5) 2560 512 := by unfold Span; decide +kernel
private theorem node5_9 : Span (gate 5) 2048 1024 := join (a := 512) (b := 512) node5_10 node5_11
private theorem node5_13 : Span (gate 5) 3072 512 := by unfold Span; decide +kernel
private theorem node5_14 : Span (gate 5) 3584 512 := by unfold Span; decide +kernel
private theorem node5_12 : Span (gate 5) 3072 1024 := join (a := 512) (b := 512) node5_13 node5_14
private theorem node5_8 : Span (gate 5) 2048 2048 := join (a := 1024) (b := 1024) node5_9 node5_12
private theorem node5_0 : Span (gate 5) 0 4096 := join (a := 2048) (b := 2048) node5_1 node5_8

theorem checked5 : Span (gate 5) 0 4096 := node5_0

#print axioms checked5
end W51.CausalW51Word353353
