import E19PaletteWord
import E19Layer06

namespace E19Data

set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem words06_000_ok : words06_000.toList.all (wordOK 6) = true := by decide +kernel
#print axioms words06_000_ok

end E19Data
