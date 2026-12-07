import TwelveSpectrumCore
import TwelveSingletonBuckets27

namespace Erdos132.TwelveSingleton
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem family27 : bucketPage27.family=true := by decide +kernel
theorem totals27 : bucketPage27.spectrumTotals=⟨3,7,4,1⟩ := by decide +kernel

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.family27
#print axioms Erdos132.TwelveSingleton.totals27
