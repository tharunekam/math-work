import W51Word353353Data

namespace W51.CausalW51Word353353
open W51.SponsorCausalStrip

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem node17_3 : Span (gate 17) 0 512 := by unfold Span; decide +kernel
private theorem node17_4 : Span (gate 17) 512 512 := by unfold Span; decide +kernel
private theorem node17_2 : Span (gate 17) 0 1024 := join (a := 512) (b := 512) node17_3 node17_4
private theorem node17_6 : Span (gate 17) 1024 512 := by unfold Span; decide +kernel
private theorem node17_7 : Span (gate 17) 1536 512 := by unfold Span; decide +kernel
private theorem node17_5 : Span (gate 17) 1024 1024 := join (a := 512) (b := 512) node17_6 node17_7
private theorem node17_1 : Span (gate 17) 0 2048 := join (a := 1024) (b := 1024) node17_2 node17_5
private theorem node17_10 : Span (gate 17) 2048 512 := by unfold Span; decide +kernel
private theorem node17_11 : Span (gate 17) 2560 512 := by unfold Span; decide +kernel
private theorem node17_9 : Span (gate 17) 2048 1024 := join (a := 512) (b := 512) node17_10 node17_11
private theorem node17_13 : Span (gate 17) 3072 512 := by unfold Span; decide +kernel
private theorem node17_14 : Span (gate 17) 3584 512 := by unfold Span; decide +kernel
private theorem node17_12 : Span (gate 17) 3072 1024 := join (a := 512) (b := 512) node17_13 node17_14
private theorem node17_8 : Span (gate 17) 2048 2048 := join (a := 1024) (b := 1024) node17_9 node17_12
private theorem node17_0 : Span (gate 17) 0 4096 := join (a := 2048) (b := 2048) node17_1 node17_8

theorem checked17 : Span (gate 17) 0 4096 := node17_0

#print axioms checked17
end W51.CausalW51Word353353
