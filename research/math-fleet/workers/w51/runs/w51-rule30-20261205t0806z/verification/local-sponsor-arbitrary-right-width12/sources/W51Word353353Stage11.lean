import W51Word353353Data

namespace W51.CausalW51Word353353
open W51.SponsorCausalStrip

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem node11_3 : Span (gate 11) 0 512 := by unfold Span; decide +kernel
private theorem node11_4 : Span (gate 11) 512 512 := by unfold Span; decide +kernel
private theorem node11_2 : Span (gate 11) 0 1024 := join (a := 512) (b := 512) node11_3 node11_4
private theorem node11_6 : Span (gate 11) 1024 512 := by unfold Span; decide +kernel
private theorem node11_7 : Span (gate 11) 1536 512 := by unfold Span; decide +kernel
private theorem node11_5 : Span (gate 11) 1024 1024 := join (a := 512) (b := 512) node11_6 node11_7
private theorem node11_1 : Span (gate 11) 0 2048 := join (a := 1024) (b := 1024) node11_2 node11_5
private theorem node11_10 : Span (gate 11) 2048 512 := by unfold Span; decide +kernel
private theorem node11_11 : Span (gate 11) 2560 512 := by unfold Span; decide +kernel
private theorem node11_9 : Span (gate 11) 2048 1024 := join (a := 512) (b := 512) node11_10 node11_11
private theorem node11_13 : Span (gate 11) 3072 512 := by unfold Span; decide +kernel
private theorem node11_14 : Span (gate 11) 3584 512 := by unfold Span; decide +kernel
private theorem node11_12 : Span (gate 11) 3072 1024 := join (a := 512) (b := 512) node11_13 node11_14
private theorem node11_8 : Span (gate 11) 2048 2048 := join (a := 1024) (b := 1024) node11_9 node11_12
private theorem node11_0 : Span (gate 11) 0 4096 := join (a := 2048) (b := 2048) node11_1 node11_8

theorem checked11 : Span (gate 11) 0 4096 := node11_0

#print axioms checked11
end W51.CausalW51Word353353
