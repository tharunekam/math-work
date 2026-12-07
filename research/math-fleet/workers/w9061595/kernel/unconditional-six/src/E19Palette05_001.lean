import E19PaletteWord
import E19Layer05

namespace E19Data

set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem words05_001_ok : words05_001.toList.all (wordOK 5) = true := by decide +kernel
#print axioms words05_001_ok

end E19Data
