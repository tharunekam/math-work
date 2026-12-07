import TwelveSpectrumCore
import TwelveSingletonBuckets24

namespace Erdos132.TwelveSingleton
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem family24 : bucketPage24.family=true := by decide +kernel
theorem totals24 : bucketPage24.spectrumTotals=⟨2,6,5,2⟩ := by decide +kernel

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.family24
#print axioms Erdos132.TwelveSingleton.totals24
