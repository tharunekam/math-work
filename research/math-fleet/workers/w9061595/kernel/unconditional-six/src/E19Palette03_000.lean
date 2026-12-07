import E19PaletteWord
import E19Layer03

namespace E19Data

set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem words03_000_ok : words03_000.toList.all (wordOK 3) = true := by decide +kernel
#print axioms words03_000_ok

end E19Data
