import TwelveSpectrumCore
import TwelveSingletonBuckets15

namespace Erdos132.TwelveSingleton
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem family15 : bucketPage15.family=true := by decide +kernel
theorem totals15 : bucketPage15.spectrumTotals=⟨11,3,3,3⟩ := by decide +kernel

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.family15
#print axioms Erdos132.TwelveSingleton.totals15
