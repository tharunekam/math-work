prelude
import Verifier
namespace GreenCore
set_option maxHeartbeats 0
set_option maxRecDepth 100000 in
theorem kernel_terminal_H1 : reject6 218 0 4 2 2 2 2 2 7 0 0x0 (0x5000401000200100000000000000, 0x2000000000000000000000000002082000017d54004444400000000) = true := by decide +kernel
#print axioms kernel_terminal_H1
end GreenCore
