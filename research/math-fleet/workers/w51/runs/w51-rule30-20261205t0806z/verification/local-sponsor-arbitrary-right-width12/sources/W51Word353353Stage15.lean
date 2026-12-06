import W51Word353353Data

namespace W51.CausalW51Word353353
open W51.SponsorCausalStrip

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem node15_3 : Span (gate 15) 0 512 := by unfold Span; decide +kernel
private theorem node15_4 : Span (gate 15) 512 512 := by unfold Span; decide +kernel
private theorem node15_2 : Span (gate 15) 0 1024 := join (a := 512) (b := 512) node15_3 node15_4
private theorem node15_6 : Span (gate 15) 1024 512 := by unfold Span; decide +kernel
private theorem node15_7 : Span (gate 15) 1536 512 := by unfold Span; decide +kernel
private theorem node15_5 : Span (gate 15) 1024 1024 := join (a := 512) (b := 512) node15_6 node15_7
private theorem node15_1 : Span (gate 15) 0 2048 := join (a := 1024) (b := 1024) node15_2 node15_5
private theorem node15_10 : Span (gate 15) 2048 512 := by unfold Span; decide +kernel
private theorem node15_11 : Span (gate 15) 2560 512 := by unfold Span; decide +kernel
private theorem node15_9 : Span (gate 15) 2048 1024 := join (a := 512) (b := 512) node15_10 node15_11
private theorem node15_13 : Span (gate 15) 3072 512 := by unfold Span; decide +kernel
private theorem node15_14 : Span (gate 15) 3584 512 := by unfold Span; decide +kernel
private theorem node15_12 : Span (gate 15) 3072 1024 := join (a := 512) (b := 512) node15_13 node15_14
private theorem node15_8 : Span (gate 15) 2048 2048 := join (a := 1024) (b := 1024) node15_9 node15_12
private theorem node15_0 : Span (gate 15) 0 4096 := join (a := 2048) (b := 2048) node15_1 node15_8

theorem checked15 : Span (gate 15) 0 4096 := node15_0

#print axioms checked15
end W51.CausalW51Word353353
