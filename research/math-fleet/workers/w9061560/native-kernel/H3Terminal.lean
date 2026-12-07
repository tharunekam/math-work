prelude
import Verifier
namespace GreenCore
set_option maxHeartbeats 0
set_option maxRecDepth 100000 in
theorem terminal_H3 : reject6 218 0 4 2 2 2 2 2 7 0 0x0 (0x5010000000100000000000000000, 0x2000000000000010001010100002083500101055500000000000000) = true := rfl
#print axioms terminal_H3
end GreenCore
