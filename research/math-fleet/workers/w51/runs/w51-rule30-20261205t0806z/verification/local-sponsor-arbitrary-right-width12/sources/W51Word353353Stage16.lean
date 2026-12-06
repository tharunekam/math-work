import W51Word353353Data

namespace W51.CausalW51Word353353
open W51.SponsorCausalStrip

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem node16_3 : Span (gate 16) 0 512 := by unfold Span; decide +kernel
private theorem node16_4 : Span (gate 16) 512 512 := by unfold Span; decide +kernel
private theorem node16_2 : Span (gate 16) 0 1024 := join (a := 512) (b := 512) node16_3 node16_4
private theorem node16_6 : Span (gate 16) 1024 512 := by unfold Span; decide +kernel
private theorem node16_7 : Span (gate 16) 1536 512 := by unfold Span; decide +kernel
private theorem node16_5 : Span (gate 16) 1024 1024 := join (a := 512) (b := 512) node16_6 node16_7
private theorem node16_1 : Span (gate 16) 0 2048 := join (a := 1024) (b := 1024) node16_2 node16_5
private theorem node16_10 : Span (gate 16) 2048 512 := by unfold Span; decide +kernel
private theorem node16_11 : Span (gate 16) 2560 512 := by unfold Span; decide +kernel
private theorem node16_9 : Span (gate 16) 2048 1024 := join (a := 512) (b := 512) node16_10 node16_11
private theorem node16_13 : Span (gate 16) 3072 512 := by unfold Span; decide +kernel
private theorem node16_14 : Span (gate 16) 3584 512 := by unfold Span; decide +kernel
private theorem node16_12 : Span (gate 16) 3072 1024 := join (a := 512) (b := 512) node16_13 node16_14
private theorem node16_8 : Span (gate 16) 2048 2048 := join (a := 1024) (b := 1024) node16_9 node16_12
private theorem node16_0 : Span (gate 16) 0 4096 := join (a := 2048) (b := 2048) node16_1 node16_8

theorem checked16 : Span (gate 16) 0 4096 := node16_0

#print axioms checked16
end W51.CausalW51Word353353
