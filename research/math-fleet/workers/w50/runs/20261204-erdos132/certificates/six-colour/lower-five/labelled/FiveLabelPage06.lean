import FiveLabelledKeys

namespace Erdos132.FiveLabelled
open Erdos132.FiveSixSeed (Key)
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def block06 : List Key := [(6,582071368),(6,615625800),(5,592065608),(5,474625096),(5,342504520),(5,610939976),(5,327824456),(5,474887240),(5,609104968),(5,445527112),(6,615396424),(5,592589896),(5,577909832),(4,453841032),(4,460132488),(3,41096),(3,302030984),(3,306225288),(4,459317384),(3,269000840),(4,306290824),(5,612999304),(5,340893832),(5,609329288),(5,311533704),(5,579969160),(5,345088136),(5,613523592),(6,764518536),(5,204517512),(5,1159304),(5,203829384)]
theorem accepted06 : block06.all allOrders=true := by decide +kernel
end Erdos132.FiveLabelled
#print axioms Erdos132.FiveLabelled.accepted06
