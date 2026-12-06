import W51Word353353Data

namespace W51.CausalW51Word353353
open W51.SponsorCausalStrip

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem node13_3 : Span (gate 13) 0 512 := by unfold Span; decide +kernel
private theorem node13_4 : Span (gate 13) 512 512 := by unfold Span; decide +kernel
private theorem node13_2 : Span (gate 13) 0 1024 := join (a := 512) (b := 512) node13_3 node13_4
private theorem node13_6 : Span (gate 13) 1024 512 := by unfold Span; decide +kernel
private theorem node13_7 : Span (gate 13) 1536 512 := by unfold Span; decide +kernel
private theorem node13_5 : Span (gate 13) 1024 1024 := join (a := 512) (b := 512) node13_6 node13_7
private theorem node13_1 : Span (gate 13) 0 2048 := join (a := 1024) (b := 1024) node13_2 node13_5
private theorem node13_10 : Span (gate 13) 2048 512 := by unfold Span; decide +kernel
private theorem node13_11 : Span (gate 13) 2560 512 := by unfold Span; decide +kernel
private theorem node13_9 : Span (gate 13) 2048 1024 := join (a := 512) (b := 512) node13_10 node13_11
private theorem node13_13 : Span (gate 13) 3072 512 := by unfold Span; decide +kernel
private theorem node13_14 : Span (gate 13) 3584 512 := by unfold Span; decide +kernel
private theorem node13_12 : Span (gate 13) 3072 1024 := join (a := 512) (b := 512) node13_13 node13_14
private theorem node13_8 : Span (gate 13) 2048 2048 := join (a := 1024) (b := 1024) node13_9 node13_12
private theorem node13_0 : Span (gate 13) 0 4096 := join (a := 2048) (b := 2048) node13_1 node13_8

theorem checked13 : Span (gate 13) 0 4096 := node13_0

#print axioms checked13
end W51.CausalW51Word353353
