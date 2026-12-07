import TwelveSpectrumCore
import TwelveSingletonBuckets18

namespace Erdos132.TwelveSingleton
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem family18 : bucketPage18.family=true := by decide +kernel
theorem totals18 : bucketPage18.spectrumTotals=⟨0,2,0,0⟩ := by decide +kernel

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.family18
#print axioms Erdos132.TwelveSingleton.totals18
