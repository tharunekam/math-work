import TwelveSpectrumCore
import TwelveSingletonBuckets22

namespace Erdos132.TwelveSingleton
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem family22 : bucketPage22.family=true := by decide +kernel
theorem totals22 : bucketPage22.spectrumTotals=⟨8,3,4,0⟩ := by decide +kernel

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.family22
#print axioms Erdos132.TwelveSingleton.totals22
