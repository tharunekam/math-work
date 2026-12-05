import Carry
namespace W40WaveTape
open W40Joint

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b1 := advance initial 0 0 2 (by
  refine ⟨?value,?same⟩
  case same => conv => lhs; reduce)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b2 := advance b1 0 2 1 (by
  refine ⟨?value,?same⟩
  case same => conv => lhs; reduce)
end W40WaveTape
#print axioms W40WaveTape.b2
