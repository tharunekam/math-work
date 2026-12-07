import FiveLabelledKeys

namespace Erdos132.FiveLabelled
open Erdos132.FiveSixSeed (Key)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def block20 : List Key := [(5,594622088),(5,611399304),(5,462501512),(5,596719240),(5,479278728),(6,464598664),(4,302364296),(4,304723592),(4,438941320),(5,596227720),(4,170768008),(4,304985736),(4,325957256),(5,1160840),(5,460437128),(5,477214344),(5,611432072),(5,328316552),(5,462534280),(5,345093768),(5,613529224),(6,330413704),(6,464631432),(6,498185864),(6,766621320),(5,474363528),(5,445003400),(5,669320),(6,755644040),(5,606746248),(5,306853512),(5,323630728)]
theorem accepted20 : block20.all allOrders=true := by decide +kernel
end Erdos132.FiveLabelled
#print axioms Erdos132.FiveLabelled.accepted20
