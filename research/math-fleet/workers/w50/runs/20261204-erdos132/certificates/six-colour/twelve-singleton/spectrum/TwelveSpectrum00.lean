import TwelveSpectrumCore
import TwelveSingletonBuckets00

namespace Erdos132.TwelveSingleton
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem family00 : bucketPage00.family=true := by decide +kernel
theorem totals00 : bucketPage00.spectrumTotals=⟨9,4,6,1⟩ := by decide +kernel

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.family00
#print axioms Erdos132.TwelveSingleton.totals00
