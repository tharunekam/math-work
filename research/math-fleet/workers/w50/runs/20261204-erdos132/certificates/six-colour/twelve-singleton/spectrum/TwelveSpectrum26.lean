import TwelveSpectrumCore
import TwelveSingletonBuckets26

namespace Erdos132.TwelveSingleton
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem family26 : bucketPage26.family=true := by decide +kernel
theorem totals26 : bucketPage26.spectrumTotals=⟨3,7,5,0⟩ := by decide +kernel

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.family26
#print axioms Erdos132.TwelveSingleton.totals26
