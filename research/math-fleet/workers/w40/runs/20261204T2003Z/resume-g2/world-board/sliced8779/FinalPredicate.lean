import Common
namespace W40FinalWaveTest
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def verified : PLift (W40Joint.closed = true) := ⟨by decide +kernel⟩
end W40FinalWaveTest
#print axioms W40FinalWaveTest.verified
