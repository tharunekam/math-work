import E19PaletteWord
import E19Layer02

namespace E19Data

set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem words02_000_ok : words02_000.toList.all (wordOK 2) = true := by decide +kernel
#print axioms words02_000_ok

end E19Data
