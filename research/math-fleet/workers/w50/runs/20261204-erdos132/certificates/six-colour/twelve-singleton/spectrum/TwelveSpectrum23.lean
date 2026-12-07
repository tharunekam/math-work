import TwelveSpectrumCore
import TwelveSingletonBuckets23

namespace Erdos132.TwelveSingleton
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem family23 : bucketPage23.family=true := by decide +kernel
theorem totals23 : bucketPage23.spectrumTotals=⟨11,4,4,1⟩ := by decide +kernel

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.family23
#print axioms Erdos132.TwelveSingleton.totals23
