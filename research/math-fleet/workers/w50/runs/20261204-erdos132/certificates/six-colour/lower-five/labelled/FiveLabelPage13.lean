import FiveLabelledKeys

namespace Erdos132.FiveLabelled
open Erdos132.FiveSixSeed (Key)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def block13 : List Key := [(6,733361288),(6,481703048),(6,750138504),(6,632697992),(5,57771656),(6,766609032),(6,477496968),(6,462816904),(4,189044360),(4,308844168),(5,310941320),(5,193500808),(4,443324040),(5,476878472),(5,176985736),(4,174659208),(4,443094664),(4,321721992),(4,325916296),(5,611128968),(5,311236232),(5,479008392),(5,611391112),(5,596711048),(6,615585416),(4,628360),(4,438933128),(4,441030280),(4,189372040),(4,457807496),(4,459904648),(5,462001800)]
theorem accepted13 : block13.all allOrders=true := by decide +kernel
end Erdos132.FiveLabelled
#print axioms Erdos132.FiveLabelled.accepted13
