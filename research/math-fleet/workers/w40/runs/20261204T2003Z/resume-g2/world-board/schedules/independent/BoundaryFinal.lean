import WaveBoundary22

namespace W40BoundarySink
set_option maxRecDepth 131072 in
set_option maxHeartbeats 100000000 in
def conflicts : PLift (W40PackedBoard.conflicts WaveBoundary22.board 1040 = (1 <<< 17329)-1) :=
  ⟨by decide +kernel⟩
end W40BoundarySink
#print axioms W40BoundarySink.conflicts
