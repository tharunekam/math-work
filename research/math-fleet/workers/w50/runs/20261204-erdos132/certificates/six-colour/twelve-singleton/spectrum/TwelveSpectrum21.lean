import TwelveSpectrumCore
import TwelveSingletonBuckets21

namespace Erdos132.TwelveSingleton
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem family21 : bucketPage21.family=true := by decide +kernel
theorem totals21 : bucketPage21.spectrumTotals=⟨5,4,6,0⟩ := by decide +kernel

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.family21
#print axioms Erdos132.TwelveSingleton.totals21
