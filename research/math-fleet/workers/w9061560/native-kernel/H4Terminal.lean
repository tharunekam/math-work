prelude
import Verifier
namespace GreenCore
set_option maxHeartbeats 0
set_option maxRecDepth 100000 in
theorem terminal_H4 : reject6 218 0 4 2 2 2 2 2 7 0 0x0 (0x5000000000400040000000000000, 0x2000000000000000400144405042086500004155500000000000000) = true := rfl
#print axioms terminal_H4
end GreenCore
