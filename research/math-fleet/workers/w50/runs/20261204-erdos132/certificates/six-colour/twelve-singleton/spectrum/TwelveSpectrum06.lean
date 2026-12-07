import TwelveSpectrumCore
import TwelveSingletonBuckets06

namespace Erdos132.TwelveSingleton
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem family06 : bucketPage06.family=true := by decide +kernel
theorem totals06 : bucketPage06.spectrumTotals=⟨7,4,0,0⟩ := by decide +kernel

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.family06
#print axioms Erdos132.TwelveSingleton.totals06
