import TwelveSpectrumCore
import TwelveSingletonBuckets12

namespace Erdos132.TwelveSingleton
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem family12 : bucketPage12.family=true := by decide +kernel
theorem totals12 : bucketPage12.spectrumTotals=⟨3,7,4,1⟩ := by decide +kernel

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.family12
#print axioms Erdos132.TwelveSingleton.totals12
