import TwelveSpectrumCore
import TwelveSingletonBuckets11

namespace Erdos132.TwelveSingleton
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem family11 : bucketPage11.family=true := by decide +kernel
theorem totals11 : bucketPage11.spectrumTotals=⟨3,7,4,1⟩ := by decide +kernel

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.family11
#print axioms Erdos132.TwelveSingleton.totals11
