import TwelveSpectrumCore
import TwelveSingletonBuckets01

namespace Erdos132.TwelveSingleton
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem family01 : bucketPage01.family=true := by decide +kernel
theorem totals01 : bucketPage01.spectrumTotals=⟨5,5,4,1⟩ := by decide +kernel

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.family01
#print axioms Erdos132.TwelveSingleton.totals01
