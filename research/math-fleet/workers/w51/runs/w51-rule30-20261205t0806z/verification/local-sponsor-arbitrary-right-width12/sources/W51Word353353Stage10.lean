import W51Word353353Data

namespace W51.CausalW51Word353353
open W51.SponsorCausalStrip

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem node10_3 : Span (gate 10) 0 512 := by unfold Span; decide +kernel
private theorem node10_4 : Span (gate 10) 512 512 := by unfold Span; decide +kernel
private theorem node10_2 : Span (gate 10) 0 1024 := join (a := 512) (b := 512) node10_3 node10_4
private theorem node10_6 : Span (gate 10) 1024 512 := by unfold Span; decide +kernel
private theorem node10_7 : Span (gate 10) 1536 512 := by unfold Span; decide +kernel
private theorem node10_5 : Span (gate 10) 1024 1024 := join (a := 512) (b := 512) node10_6 node10_7
private theorem node10_1 : Span (gate 10) 0 2048 := join (a := 1024) (b := 1024) node10_2 node10_5
private theorem node10_10 : Span (gate 10) 2048 512 := by unfold Span; decide +kernel
private theorem node10_11 : Span (gate 10) 2560 512 := by unfold Span; decide +kernel
private theorem node10_9 : Span (gate 10) 2048 1024 := join (a := 512) (b := 512) node10_10 node10_11
private theorem node10_13 : Span (gate 10) 3072 512 := by unfold Span; decide +kernel
private theorem node10_14 : Span (gate 10) 3584 512 := by unfold Span; decide +kernel
private theorem node10_12 : Span (gate 10) 3072 1024 := join (a := 512) (b := 512) node10_13 node10_14
private theorem node10_8 : Span (gate 10) 2048 2048 := join (a := 1024) (b := 1024) node10_9 node10_12
private theorem node10_0 : Span (gate 10) 0 4096 := join (a := 2048) (b := 2048) node10_1 node10_8

theorem checked10 : Span (gate 10) 0 4096 := node10_0

#print axioms checked10
end W51.CausalW51Word353353
