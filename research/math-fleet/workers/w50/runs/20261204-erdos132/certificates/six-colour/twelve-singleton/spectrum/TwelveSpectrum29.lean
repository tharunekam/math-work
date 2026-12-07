import TwelveSpectrumCore
import TwelveSingletonBuckets29

namespace Erdos132.TwelveSingleton
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem family29 : bucketPage29.family=true := by decide +kernel
theorem totals29 : bucketPage29.spectrumTotals=⟨9,1,4,1⟩ := by decide +kernel

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.family29
#print axioms Erdos132.TwelveSingleton.totals29
