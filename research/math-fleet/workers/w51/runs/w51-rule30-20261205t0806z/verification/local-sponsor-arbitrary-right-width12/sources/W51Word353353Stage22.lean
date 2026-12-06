import W51Word353353Data

namespace W51.CausalW51Word353353
open W51.SponsorCausalStrip

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem node22_3 : Span (gate 22) 0 512 := by unfold Span; decide +kernel
private theorem node22_4 : Span (gate 22) 512 512 := by unfold Span; decide +kernel
private theorem node22_2 : Span (gate 22) 0 1024 := join (a := 512) (b := 512) node22_3 node22_4
private theorem node22_6 : Span (gate 22) 1024 512 := by unfold Span; decide +kernel
private theorem node22_7 : Span (gate 22) 1536 512 := by unfold Span; decide +kernel
private theorem node22_5 : Span (gate 22) 1024 1024 := join (a := 512) (b := 512) node22_6 node22_7
private theorem node22_1 : Span (gate 22) 0 2048 := join (a := 1024) (b := 1024) node22_2 node22_5
private theorem node22_10 : Span (gate 22) 2048 512 := by unfold Span; decide +kernel
private theorem node22_11 : Span (gate 22) 2560 512 := by unfold Span; decide +kernel
private theorem node22_9 : Span (gate 22) 2048 1024 := join (a := 512) (b := 512) node22_10 node22_11
private theorem node22_13 : Span (gate 22) 3072 512 := by unfold Span; decide +kernel
private theorem node22_14 : Span (gate 22) 3584 512 := by unfold Span; decide +kernel
private theorem node22_12 : Span (gate 22) 3072 1024 := join (a := 512) (b := 512) node22_13 node22_14
private theorem node22_8 : Span (gate 22) 2048 2048 := join (a := 1024) (b := 1024) node22_9 node22_12
private theorem node22_0 : Span (gate 22) 0 4096 := join (a := 2048) (b := 2048) node22_1 node22_8

theorem checked22 : Span (gate 22) 0 4096 := node22_0

#print axioms checked22
end W51.CausalW51Word353353
