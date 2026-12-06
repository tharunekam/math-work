import SparseEndpoints
namespace W402.EndpointSample.SparseFifteen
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
theorem checked : sparseHybrid 20 rows 16 980536 980536 980536 = 980536 := by decide +kernel
end W402.EndpointSample.SparseFifteen
#print axioms W402.EndpointSample.SparseFifteen.checked
