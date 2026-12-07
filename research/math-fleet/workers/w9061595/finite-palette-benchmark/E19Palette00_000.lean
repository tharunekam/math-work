import E19PaletteWord
import E19Layer00

namespace E19Data

set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem words00_000_ok : words00_000.toList.all (wordOK 0) = true := by decide +kernel
#print axioms words00_000_ok

end E19Data
