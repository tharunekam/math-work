import E19PaletteWord
import E19BenchMidWords

namespace E19Data

set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem words10_000_ok : words10_000.toList.all (wordOK 10) = true := by decide +kernel
#print axioms words10_000_ok

end E19Data
