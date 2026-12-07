import TwelveSpectrumCore
import TwelveSingletonBuckets16

namespace Erdos132.TwelveSingleton
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem family16 : bucketPage16.family=true := by decide +kernel
theorem totals16 : bucketPage16.spectrumTotals=⟨8,2,5,0⟩ := by decide +kernel

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.family16
#print axioms Erdos132.TwelveSingleton.totals16
