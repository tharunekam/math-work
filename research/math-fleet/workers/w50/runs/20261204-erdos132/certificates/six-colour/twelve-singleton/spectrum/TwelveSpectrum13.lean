import TwelveSpectrumCore
import TwelveSingletonBuckets13

namespace Erdos132.TwelveSingleton
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem family13 : bucketPage13.family=true := by decide +kernel
theorem totals13 : bucketPage13.spectrumTotals=⟨4,5,6,0⟩ := by decide +kernel

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.family13
#print axioms Erdos132.TwelveSingleton.totals13
