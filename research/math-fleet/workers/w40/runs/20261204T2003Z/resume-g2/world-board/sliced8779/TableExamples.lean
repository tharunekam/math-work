import Common
namespace W40TableTests
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
def first : PLift (W40Joint.inspectBlock 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
def mid : PLift (W40Joint.inspectBlock 70 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
def last : PLift (W40Joint.inspectBlock 137 = true) := ⟨by decide +kernel⟩
end W40TableTests
#print axioms W40Joint.geometric
#print axioms W40TableTests.mid
