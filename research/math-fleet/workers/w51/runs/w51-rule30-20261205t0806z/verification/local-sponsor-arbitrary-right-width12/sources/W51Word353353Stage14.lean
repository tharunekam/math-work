import W51Word353353Data

namespace W51.CausalW51Word353353
open W51.SponsorCausalStrip

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem node14_3 : Span (gate 14) 0 512 := by unfold Span; decide +kernel
private theorem node14_4 : Span (gate 14) 512 512 := by unfold Span; decide +kernel
private theorem node14_2 : Span (gate 14) 0 1024 := join (a := 512) (b := 512) node14_3 node14_4
private theorem node14_6 : Span (gate 14) 1024 512 := by unfold Span; decide +kernel
private theorem node14_7 : Span (gate 14) 1536 512 := by unfold Span; decide +kernel
private theorem node14_5 : Span (gate 14) 1024 1024 := join (a := 512) (b := 512) node14_6 node14_7
private theorem node14_1 : Span (gate 14) 0 2048 := join (a := 1024) (b := 1024) node14_2 node14_5
private theorem node14_10 : Span (gate 14) 2048 512 := by unfold Span; decide +kernel
private theorem node14_11 : Span (gate 14) 2560 512 := by unfold Span; decide +kernel
private theorem node14_9 : Span (gate 14) 2048 1024 := join (a := 512) (b := 512) node14_10 node14_11
private theorem node14_13 : Span (gate 14) 3072 512 := by unfold Span; decide +kernel
private theorem node14_14 : Span (gate 14) 3584 512 := by unfold Span; decide +kernel
private theorem node14_12 : Span (gate 14) 3072 1024 := join (a := 512) (b := 512) node14_13 node14_14
private theorem node14_8 : Span (gate 14) 2048 2048 := join (a := 1024) (b := 1024) node14_9 node14_12
private theorem node14_0 : Span (gate 14) 0 4096 := join (a := 2048) (b := 2048) node14_1 node14_8

theorem checked14 : Span (gate 14) 0 4096 := node14_0

#print axioms checked14
end W51.CausalW51Word353353
