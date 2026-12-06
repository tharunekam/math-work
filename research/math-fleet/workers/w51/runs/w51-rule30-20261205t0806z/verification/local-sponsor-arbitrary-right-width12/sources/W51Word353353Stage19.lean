import W51Word353353Data

namespace W51.CausalW51Word353353
open W51.SponsorCausalStrip

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem node19_3 : Span (gate 19) 0 512 := by unfold Span; decide +kernel
private theorem node19_4 : Span (gate 19) 512 512 := by unfold Span; decide +kernel
private theorem node19_2 : Span (gate 19) 0 1024 := join (a := 512) (b := 512) node19_3 node19_4
private theorem node19_6 : Span (gate 19) 1024 512 := by unfold Span; decide +kernel
private theorem node19_7 : Span (gate 19) 1536 512 := by unfold Span; decide +kernel
private theorem node19_5 : Span (gate 19) 1024 1024 := join (a := 512) (b := 512) node19_6 node19_7
private theorem node19_1 : Span (gate 19) 0 2048 := join (a := 1024) (b := 1024) node19_2 node19_5
private theorem node19_10 : Span (gate 19) 2048 512 := by unfold Span; decide +kernel
private theorem node19_11 : Span (gate 19) 2560 512 := by unfold Span; decide +kernel
private theorem node19_9 : Span (gate 19) 2048 1024 := join (a := 512) (b := 512) node19_10 node19_11
private theorem node19_13 : Span (gate 19) 3072 512 := by unfold Span; decide +kernel
private theorem node19_14 : Span (gate 19) 3584 512 := by unfold Span; decide +kernel
private theorem node19_12 : Span (gate 19) 3072 1024 := join (a := 512) (b := 512) node19_13 node19_14
private theorem node19_8 : Span (gate 19) 2048 2048 := join (a := 1024) (b := 1024) node19_9 node19_12
private theorem node19_0 : Span (gate 19) 0 4096 := join (a := 2048) (b := 2048) node19_1 node19_8

theorem checked19 : Span (gate 19) 0 4096 := node19_0

#print axioms checked19
end W51.CausalW51Word353353
