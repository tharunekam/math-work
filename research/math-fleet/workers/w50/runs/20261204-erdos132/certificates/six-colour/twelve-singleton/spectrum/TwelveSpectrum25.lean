import TwelveSpectrumCore
import TwelveSingletonBuckets25

namespace Erdos132.TwelveSingleton
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem family25 : bucketPage25.family=true := by decide +kernel
theorem totals25 : bucketPage25.spectrumTotals=⟨6,5,4,0⟩ := by decide +kernel

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.family25
#print axioms Erdos132.TwelveSingleton.totals25
