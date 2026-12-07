import TwelveSpectrumCore
import TwelveSingletonBuckets09

namespace Erdos132.TwelveSingleton
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem family09 : bucketPage09.family=true := by decide +kernel
theorem totals09 : bucketPage09.spectrumTotals=⟨12,4,4,0⟩ := by decide +kernel

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.family09
#print axioms Erdos132.TwelveSingleton.totals09
