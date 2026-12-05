import ActualBoard
import Data
namespace W40DirectionChunk
open W40PackedBoard W40Joint W40SeedBenchmark
def mask := (1 <<< 17329)-1
def block := (numbers ((waveMasks[0]?).getD #[])).take 256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def normalized : {b : Board // W40Directed.sweep block read
    (W40DirectionTable.lookup (W40DirectionTable.masks 0)) mask 0 board = b} := by
  refine ⟨?value, ?equal⟩
  case equal => conv => lhs; reduce
theorem checked : W40Directed.sweep block read
    (W40DirectionTable.lookup (W40DirectionTable.masks 0)) mask 0 board = normalized.val := normalized.property
end W40DirectionChunk
#print axioms W40DirectionChunk.checked
