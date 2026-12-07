import TwelveSpectrumCore
import TwelveSingletonBuckets17

namespace Erdos132.TwelveSingleton
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem family17 : bucketPage17.family=true := by decide +kernel
theorem totals17 : bucketPage17.spectrumTotals=⟨4,1,2,0⟩ := by decide +kernel

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.family17
#print axioms Erdos132.TwelveSingleton.totals17
