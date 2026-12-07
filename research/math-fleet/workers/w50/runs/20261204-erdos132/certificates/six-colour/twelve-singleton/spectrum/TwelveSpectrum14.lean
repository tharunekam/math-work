import TwelveSpectrumCore
import TwelveSingletonBuckets14

namespace Erdos132.TwelveSingleton
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem family14 : bucketPage14.family=true := by decide +kernel
theorem totals14 : bucketPage14.spectrumTotals=⟨8,6,0,1⟩ := by decide +kernel

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.family14
#print axioms Erdos132.TwelveSingleton.totals14
