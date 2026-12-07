import FiveLabelledKeys

namespace Erdos132.FiveLabelled
open Erdos132.FiveSixSeed (Key)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def block00 : List Key := [(2,2363968),(3,155750976),(3,289968704),(4,458035776),(4,443355712),(3,155755072),(3,289972800),(4,459874880),(4,174924352),(4,309142080),(4,443359808),(4,460137024),(5,611131968),(5,596451904),(4,308650560),(5,344826432),(5,328311360),(3,287638592),(3,302519360),(3,304616512),(3,4723776),(3,155718720),(3,306713664),(4,309105728),(4,441259072),(4,458036288),(4,158143552),(4,174920768),(4,443356224),(4,325915712),(4,460133440),(5,611128384)]
theorem accepted00 : block00.all allOrders=true := by decide +kernel
end Erdos132.FiveLabelled
#print axioms Erdos132.FiveLabelled.accepted00
