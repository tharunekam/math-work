import HybridEndpoints
namespace W402.EndpointSample.ReferenceFifteen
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
  | 9 => 524312
  | 10 => 8464
  | 11 => 81952
  | 12 => 262288
  | 13 => 164864
  | 14 => 264192
  | 15 => 8192
  | 16 => 2048
  | 17 => 8192
  | 18 => 20480
  | 19 => 512
  | _ => 0
private def neighbors (u : Nat) := (List.range 20).filter (fun v => (rows u).testBit v)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked : (endpoints neighbors 3 16 (2^16) ||| endpoints neighbors 7 16 (2^16) ||| endpoints neighbors 15 16 (2^16)) &&& 980536 = 980536 := by decide +kernel
end W402.EndpointSample.ReferenceFifteen
#print axioms W402.EndpointSample.ReferenceFifteen.checked
