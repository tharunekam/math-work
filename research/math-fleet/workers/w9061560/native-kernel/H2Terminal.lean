prelude
import Verifier
namespace GreenCore
set_option maxHeartbeats 0
set_option maxRecDepth 100000 in
theorem terminal_H2 : reject6 218 0 4 2 2 2 2 2 7 0 0x0 (0x5000000000404000000000000000, 0x2000000000000040000040405042086000404001500000000000000) = true := rfl
#print axioms terminal_H2
end GreenCore
