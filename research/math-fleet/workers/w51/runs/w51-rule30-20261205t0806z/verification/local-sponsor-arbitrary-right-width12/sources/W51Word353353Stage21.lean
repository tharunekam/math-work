import W51Word353353Data

namespace W51.CausalW51Word353353
open W51.SponsorCausalStrip

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem node21_3 : Span (gate 21) 0 512 := by unfold Span; decide +kernel
private theorem node21_4 : Span (gate 21) 512 512 := by unfold Span; decide +kernel
private theorem node21_2 : Span (gate 21) 0 1024 := join (a := 512) (b := 512) node21_3 node21_4
private theorem node21_6 : Span (gate 21) 1024 512 := by unfold Span; decide +kernel
private theorem node21_7 : Span (gate 21) 1536 512 := by unfold Span; decide +kernel
private theorem node21_5 : Span (gate 21) 1024 1024 := join (a := 512) (b := 512) node21_6 node21_7
private theorem node21_1 : Span (gate 21) 0 2048 := join (a := 1024) (b := 1024) node21_2 node21_5
private theorem node21_10 : Span (gate 21) 2048 512 := by unfold Span; decide +kernel
private theorem node21_11 : Span (gate 21) 2560 512 := by unfold Span; decide +kernel
private theorem node21_9 : Span (gate 21) 2048 1024 := join (a := 512) (b := 512) node21_10 node21_11
private theorem node21_13 : Span (gate 21) 3072 512 := by unfold Span; decide +kernel
private theorem node21_14 : Span (gate 21) 3584 512 := by unfold Span; decide +kernel
private theorem node21_12 : Span (gate 21) 3072 1024 := join (a := 512) (b := 512) node21_13 node21_14
private theorem node21_8 : Span (gate 21) 2048 2048 := join (a := 1024) (b := 1024) node21_9 node21_12
private theorem node21_0 : Span (gate 21) 0 4096 := join (a := 2048) (b := 2048) node21_1 node21_8

theorem checked21 : Span (gate 21) 0 4096 := node21_0

#print axioms checked21
end W51.CausalW51Word353353
