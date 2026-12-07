import TwelveSpectrumCore
import TwelveSingletonBuckets03

namespace Erdos132.TwelveSingleton
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem family03 : bucketPage03.family=true := by decide +kernel
theorem totals03 : bucketPage03.spectrumTotals=⟨6,5,4,0⟩ := by decide +kernel

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.family03
#print axioms Erdos132.TwelveSingleton.totals03
