import TwelveSpectrumCore
import TwelveSingletonBuckets04

namespace Erdos132.TwelveSingleton
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem family04 : bucketPage04.family=true := by decide +kernel
theorem totals04 : bucketPage04.spectrumTotals=⟨7,4,3,0⟩ := by decide +kernel

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.family04
#print axioms Erdos132.TwelveSingleton.totals04
