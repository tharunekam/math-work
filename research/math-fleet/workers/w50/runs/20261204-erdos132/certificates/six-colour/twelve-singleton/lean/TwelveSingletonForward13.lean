import TwelveSingletonIndex

namespace Erdos132.TwelveSingleton

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem forwardPage13 : inputPage13.all (cardCheck index)=true := by decide +kernel

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.forwardPage13
