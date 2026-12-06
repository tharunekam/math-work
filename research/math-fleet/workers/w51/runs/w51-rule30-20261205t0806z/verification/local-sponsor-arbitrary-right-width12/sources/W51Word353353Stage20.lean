import W51Word353353Data

namespace W51.CausalW51Word353353
open W51.SponsorCausalStrip

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem node20_3 : Span (gate 20) 0 512 := by unfold Span; decide +kernel
private theorem node20_4 : Span (gate 20) 512 512 := by unfold Span; decide +kernel
private theorem node20_2 : Span (gate 20) 0 1024 := join (a := 512) (b := 512) node20_3 node20_4
private theorem node20_6 : Span (gate 20) 1024 512 := by unfold Span; decide +kernel
private theorem node20_7 : Span (gate 20) 1536 512 := by unfold Span; decide +kernel
private theorem node20_5 : Span (gate 20) 1024 1024 := join (a := 512) (b := 512) node20_6 node20_7
private theorem node20_1 : Span (gate 20) 0 2048 := join (a := 1024) (b := 1024) node20_2 node20_5
private theorem node20_10 : Span (gate 20) 2048 512 := by unfold Span; decide +kernel
private theorem node20_11 : Span (gate 20) 2560 512 := by unfold Span; decide +kernel
private theorem node20_9 : Span (gate 20) 2048 1024 := join (a := 512) (b := 512) node20_10 node20_11
private theorem node20_13 : Span (gate 20) 3072 512 := by unfold Span; decide +kernel
private theorem node20_14 : Span (gate 20) 3584 512 := by unfold Span; decide +kernel
private theorem node20_12 : Span (gate 20) 3072 1024 := join (a := 512) (b := 512) node20_13 node20_14
private theorem node20_8 : Span (gate 20) 2048 2048 := join (a := 1024) (b := 1024) node20_9 node20_12
private theorem node20_0 : Span (gate 20) 0 4096 := join (a := 2048) (b := 2048) node20_1 node20_8

theorem checked20 : Span (gate 20) 0 4096 := node20_0

#print axioms checked20
end W51.CausalW51Word353353
