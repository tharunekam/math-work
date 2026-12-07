import TwelveSpectrumCore
import TwelveSingletonBuckets05

namespace Erdos132.TwelveSingleton
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem family05 : bucketPage05.family=true := by decide +kernel
theorem totals05 : bucketPage05.spectrumTotals=⟨2,4,2,1⟩ := by decide +kernel

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.family05
#print axioms Erdos132.TwelveSingleton.totals05
