import W51Word353353Data

namespace W51.CausalW51Word353353
open W51.SponsorCausalStrip

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem node12_3 : Span (gate 12) 0 512 := by unfold Span; decide +kernel
private theorem node12_4 : Span (gate 12) 512 512 := by unfold Span; decide +kernel
private theorem node12_2 : Span (gate 12) 0 1024 := join (a := 512) (b := 512) node12_3 node12_4
private theorem node12_6 : Span (gate 12) 1024 512 := by unfold Span; decide +kernel
private theorem node12_7 : Span (gate 12) 1536 512 := by unfold Span; decide +kernel
private theorem node12_5 : Span (gate 12) 1024 1024 := join (a := 512) (b := 512) node12_6 node12_7
private theorem node12_1 : Span (gate 12) 0 2048 := join (a := 1024) (b := 1024) node12_2 node12_5
private theorem node12_10 : Span (gate 12) 2048 512 := by unfold Span; decide +kernel
private theorem node12_11 : Span (gate 12) 2560 512 := by unfold Span; decide +kernel
private theorem node12_9 : Span (gate 12) 2048 1024 := join (a := 512) (b := 512) node12_10 node12_11
private theorem node12_13 : Span (gate 12) 3072 512 := by unfold Span; decide +kernel
private theorem node12_14 : Span (gate 12) 3584 512 := by unfold Span; decide +kernel
private theorem node12_12 : Span (gate 12) 3072 1024 := join (a := 512) (b := 512) node12_13 node12_14
private theorem node12_8 : Span (gate 12) 2048 2048 := join (a := 1024) (b := 1024) node12_9 node12_12
private theorem node12_0 : Span (gate 12) 0 4096 := join (a := 2048) (b := 2048) node12_1 node12_8

theorem checked12 : Span (gate 12) 0 4096 := node12_0

#print axioms checked12
end W51.CausalW51Word353353
