import TwelveSpectrumCore
import TwelveSingletonBuckets19

namespace Erdos132.TwelveSingleton
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem family19 : bucketPage19.family=true := by decide +kernel
theorem totals19 : bucketPage19.spectrumTotals=⟨12,2,4,2⟩ := by decide +kernel

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.family19
#print axioms Erdos132.TwelveSingleton.totals19
