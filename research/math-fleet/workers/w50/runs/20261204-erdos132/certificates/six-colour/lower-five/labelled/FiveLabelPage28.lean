import FiveLabelledKeys

namespace Erdos132.FiveLabelled
open Erdos132.FiveSixSeed (Key)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def block28 : List Key := [(6,342804104),(6,445564552),(6,579782280),(6,630113928),(6,764331656),(6,699319944),(6,464438920),(6,732874376),(6,749651592),(6,497993352),(6,766428808),(6,303220360),(6,592627336),(6,577947272),(6,494061192),(6,464701064),(6,725010056),(6,758564488),(6,695649928),(6,460768904),(6,477546120),(6,597083784),(6,431408776),(6,196527752),(6,498517640),(6,766953096)]
theorem accepted28 : block28.all allOrders=true := by decide +kernel
end Erdos132.FiveLabelled
#print axioms Erdos132.FiveLabelled.accepted28
