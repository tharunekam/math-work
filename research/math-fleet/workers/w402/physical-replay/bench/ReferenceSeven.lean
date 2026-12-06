import HybridEndpoints
namespace W402.EndpointSample.ReferenceSeven
open W402.EndpointMasks
private def rows : Nat → Nat
  | 0 => 132
  | 1 => 320
  | 2 => 137
  | 3 => 532
  | 4 => 5672
  | 5 => 2128
  | 6 => 290
  | 7 => 4101
  | 8 => 1090
  | 9 => 24
  | 10 => 8464
  | 11 => 81952
  | 12 => 144
  | 13 => 164864
  | 14 => 2048
  | 15 => 8192
  | 16 => 2048
  | 17 => 8192
  | _ => 0
private def neighbors (u : Nat) := (List.range 18).filter (fun v => (rows u).testBit v)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked : (endpoints neighbors 3 9 (2^9) ||| endpoints neighbors 7 9 (2^9) ||| endpoints neighbors 15 9 (2^9)) &&& 261152 = 261152 := by decide +kernel
end W402.EndpointSample.ReferenceSeven
#print axioms W402.EndpointSample.ReferenceSeven.checked
