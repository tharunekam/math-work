import W51Word353353Data

namespace W51.CausalW51Word353353
open W51.SponsorCausalStrip

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem node18_3 : Span (gate 18) 0 512 := by unfold Span; decide +kernel
private theorem node18_4 : Span (gate 18) 512 512 := by unfold Span; decide +kernel
private theorem node18_2 : Span (gate 18) 0 1024 := join (a := 512) (b := 512) node18_3 node18_4
private theorem node18_6 : Span (gate 18) 1024 512 := by unfold Span; decide +kernel
private theorem node18_7 : Span (gate 18) 1536 512 := by unfold Span; decide +kernel
private theorem node18_5 : Span (gate 18) 1024 1024 := join (a := 512) (b := 512) node18_6 node18_7
private theorem node18_1 : Span (gate 18) 0 2048 := join (a := 1024) (b := 1024) node18_2 node18_5
private theorem node18_10 : Span (gate 18) 2048 512 := by unfold Span; decide +kernel
private theorem node18_11 : Span (gate 18) 2560 512 := by unfold Span; decide +kernel
private theorem node18_9 : Span (gate 18) 2048 1024 := join (a := 512) (b := 512) node18_10 node18_11
private theorem node18_13 : Span (gate 18) 3072 512 := by unfold Span; decide +kernel
private theorem node18_14 : Span (gate 18) 3584 512 := by unfold Span; decide +kernel
private theorem node18_12 : Span (gate 18) 3072 1024 := join (a := 512) (b := 512) node18_13 node18_14
private theorem node18_8 : Span (gate 18) 2048 2048 := join (a := 1024) (b := 1024) node18_9 node18_12
private theorem node18_0 : Span (gate 18) 0 4096 := join (a := 2048) (b := 2048) node18_1 node18_8

theorem checked18 : Span (gate 18) 0 4096 := node18_0

#print axioms checked18
end W51.CausalW51Word353353
