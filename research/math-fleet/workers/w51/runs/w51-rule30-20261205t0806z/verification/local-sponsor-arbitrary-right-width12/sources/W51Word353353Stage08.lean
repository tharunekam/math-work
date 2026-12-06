import W51Word353353Data

namespace W51.CausalW51Word353353
open W51.SponsorCausalStrip

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem node8_3 : Span (gate 8) 0 512 := by unfold Span; decide +kernel
private theorem node8_4 : Span (gate 8) 512 512 := by unfold Span; decide +kernel
private theorem node8_2 : Span (gate 8) 0 1024 := join (a := 512) (b := 512) node8_3 node8_4
private theorem node8_6 : Span (gate 8) 1024 512 := by unfold Span; decide +kernel
private theorem node8_7 : Span (gate 8) 1536 512 := by unfold Span; decide +kernel
private theorem node8_5 : Span (gate 8) 1024 1024 := join (a := 512) (b := 512) node8_6 node8_7
private theorem node8_1 : Span (gate 8) 0 2048 := join (a := 1024) (b := 1024) node8_2 node8_5
private theorem node8_10 : Span (gate 8) 2048 512 := by unfold Span; decide +kernel
private theorem node8_11 : Span (gate 8) 2560 512 := by unfold Span; decide +kernel
private theorem node8_9 : Span (gate 8) 2048 1024 := join (a := 512) (b := 512) node8_10 node8_11
private theorem node8_13 : Span (gate 8) 3072 512 := by unfold Span; decide +kernel
private theorem node8_14 : Span (gate 8) 3584 512 := by unfold Span; decide +kernel
private theorem node8_12 : Span (gate 8) 3072 1024 := join (a := 512) (b := 512) node8_13 node8_14
private theorem node8_8 : Span (gate 8) 2048 2048 := join (a := 1024) (b := 1024) node8_9 node8_12
private theorem node8_0 : Span (gate 8) 0 4096 := join (a := 2048) (b := 2048) node8_1 node8_8

theorem checked8 : Span (gate 8) 0 4096 := node8_0

#print axioms checked8
end W51.CausalW51Word353353
