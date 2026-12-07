import TwelveSpectrumCore
import TwelveSingletonBuckets02

namespace Erdos132.TwelveSingleton
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem family02 : bucketPage02.family=true := by decide +kernel
theorem totals02 : bucketPage02.spectrumTotals=⟨9,9,1,0⟩ := by decide +kernel

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.family02
#print axioms Erdos132.TwelveSingleton.totals02
