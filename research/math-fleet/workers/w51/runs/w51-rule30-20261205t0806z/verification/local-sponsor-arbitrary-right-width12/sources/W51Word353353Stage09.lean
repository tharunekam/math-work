import W51Word353353Data

namespace W51.CausalW51Word353353
open W51.SponsorCausalStrip

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem node9_3 : Span (gate 9) 0 512 := by unfold Span; decide +kernel
private theorem node9_4 : Span (gate 9) 512 512 := by unfold Span; decide +kernel
private theorem node9_2 : Span (gate 9) 0 1024 := join (a := 512) (b := 512) node9_3 node9_4
private theorem node9_6 : Span (gate 9) 1024 512 := by unfold Span; decide +kernel
private theorem node9_7 : Span (gate 9) 1536 512 := by unfold Span; decide +kernel
private theorem node9_5 : Span (gate 9) 1024 1024 := join (a := 512) (b := 512) node9_6 node9_7
private theorem node9_1 : Span (gate 9) 0 2048 := join (a := 1024) (b := 1024) node9_2 node9_5
private theorem node9_10 : Span (gate 9) 2048 512 := by unfold Span; decide +kernel
private theorem node9_11 : Span (gate 9) 2560 512 := by unfold Span; decide +kernel
private theorem node9_9 : Span (gate 9) 2048 1024 := join (a := 512) (b := 512) node9_10 node9_11
private theorem node9_13 : Span (gate 9) 3072 512 := by unfold Span; decide +kernel
private theorem node9_14 : Span (gate 9) 3584 512 := by unfold Span; decide +kernel
private theorem node9_12 : Span (gate 9) 3072 1024 := join (a := 512) (b := 512) node9_13 node9_14
private theorem node9_8 : Span (gate 9) 2048 2048 := join (a := 1024) (b := 1024) node9_9 node9_12
private theorem node9_0 : Span (gate 9) 0 4096 := join (a := 2048) (b := 2048) node9_1 node9_8

theorem checked9 : Span (gate 9) 0 4096 := node9_0

#print axioms checked9
end W51.CausalW51Word353353
