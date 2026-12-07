import TwelveSpectrumCore
import TwelveSingletonBuckets20

namespace Erdos132.TwelveSingleton
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem family20 : bucketPage20.family=true := by decide +kernel
theorem totals20 : bucketPage20.spectrumTotals=⟨7,4,4,0⟩ := by decide +kernel

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.family20
#print axioms Erdos132.TwelveSingleton.totals20
