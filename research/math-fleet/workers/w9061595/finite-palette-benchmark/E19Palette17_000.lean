import E19PaletteWord
import E19Layer17

namespace E19Data

set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem words17_000_ok : words17_000.toList.all (wordOK 17) = true := by decide +kernel
#print axioms words17_000_ok

end E19Data
