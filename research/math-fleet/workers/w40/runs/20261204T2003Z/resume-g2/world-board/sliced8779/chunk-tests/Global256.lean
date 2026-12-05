import ActualBoard
namespace W40GlobalChunk
open W40PackedBoard W40Joint W40SeedBenchmark
def mask := (1 <<< 17329)-1
def block (n : Nat) := (numbers ((waveMasks[0]?).getD #[])).take n
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def normalized : {b : Board // sweep ((block 256).map read) mask board = b} := by
  refine ⟨?value, ?equal⟩
  case equal => conv => lhs; reduce
theorem checked : sweep ((block 256).map read) mask board = normalized.val := normalized.property
end W40GlobalChunk
#print axioms W40GlobalChunk.checked
