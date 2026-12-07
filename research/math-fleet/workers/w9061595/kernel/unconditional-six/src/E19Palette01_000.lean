import E19PaletteWord
import E19Layer01

namespace E19Data

set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem words01_000_ok : words01_000.toList.all (wordOK 1) = true := by decide +kernel
#print axioms words01_000_ok

end E19Data
