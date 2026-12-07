import TwelveSpectrumCore
import TwelveSingletonBuckets28

namespace Erdos132.TwelveSingleton
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem family28 : bucketPage28.family=true := by decide +kernel
theorem totals28 : bucketPage28.spectrumTotals=⟨4,7,2,1⟩ := by decide +kernel

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.family28
#print axioms Erdos132.TwelveSingleton.totals28
