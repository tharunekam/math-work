import E19PaletteWord
import E19Layer04

namespace E19Data

set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem words04_000_ok : words04_000.toList.all (wordOK 4) = true := by decide +kernel
#print axioms words04_000_ok

end E19Data
