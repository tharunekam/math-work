import TwelveSpectrumCore
import TwelveSingletonBuckets07

namespace Erdos132.TwelveSingleton
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem family07 : bucketPage07.family=true := by decide +kernel
theorem totals07 : bucketPage07.spectrumTotals=⟨6,2,5,0⟩ := by decide +kernel

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.family07
#print axioms Erdos132.TwelveSingleton.totals07
