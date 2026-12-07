import TwelveSpectrumCore
import TwelveSingletonBuckets08

namespace Erdos132.TwelveSingleton
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem family08 : bucketPage08.family=true := by decide +kernel
theorem totals08 : bucketPage08.spectrumTotals=⟨8,3,4,0⟩ := by decide +kernel

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.family08
#print axioms Erdos132.TwelveSingleton.totals08
