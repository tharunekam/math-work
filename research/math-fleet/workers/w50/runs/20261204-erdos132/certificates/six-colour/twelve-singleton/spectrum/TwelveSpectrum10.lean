import TwelveSpectrumCore
import TwelveSingletonBuckets10

namespace Erdos132.TwelveSingleton
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem family10 : bucketPage10.family=true := by decide +kernel
theorem totals10 : bucketPage10.spectrumTotals=⟨4,4,5,2⟩ := by decide +kernel

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.family10
#print axioms Erdos132.TwelveSingleton.totals10
