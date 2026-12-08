prelude
import Transport
import Profile_0_0_1_1_0

namespace Fleet687.Exact157.W9061615
open Fleet687.Weighted

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem transfer_0_0_4_3_7 : TransportOK spec [(11, 0), (7, 1), (5, 1), (3, 0), (2, 0)] [(11, 7), (7, 3), (5, 4), (3, 0), (2, 0)]
    (fun n => 480 - n) (fun p r => 480 + p - r) = true := by decide +kernel

theorem blocked_0_0_4_3_7 : BlockedFromPrimes spec [(11, 7), (7, 3), (5, 4), (3, 0), (2, 0)] :=
  blocked_of_transport transfer_0_0_4_3_7 blocked_0_0_1_1_0

private theorem transfer_0_1_2_1_5 : TransportOK spec [(11, 0), (7, 1), (5, 1), (3, 0), (2, 0)] [(11, 5), (7, 1), (5, 2), (3, 1), (2, 0)]
    (fun n => 478 - n) (fun p r => 478 + p - r) = true := by decide +kernel

theorem blocked_0_1_2_1_5 : BlockedFromPrimes spec [(11, 5), (7, 1), (5, 2), (3, 1), (2, 0)] :=
  blocked_of_transport transfer_0_1_2_1_5 blocked_0_0_1_1_0

private theorem transfer_0_1_4_6_9 : TransportOK spec [(11, 0), (7, 1), (5, 1), (3, 0), (2, 0)] [(11, 9), (7, 6), (5, 4), (3, 1), (2, 0)]
    (fun n => n - 2) (fun _p r => r + 2) = true := by decide +kernel

theorem blocked_0_1_4_6_9 : BlockedFromPrimes spec [(11, 9), (7, 6), (5, 4), (3, 1), (2, 0)] :=
  blocked_of_transport transfer_0_1_4_6_9 blocked_0_0_1_1_0

private theorem transfer_0_2_0_6_3 : TransportOK spec [(11, 0), (7, 1), (5, 1), (3, 0), (2, 0)] [(11, 3), (7, 6), (5, 0), (3, 2), (2, 0)]
    (fun n => 476 - n) (fun p r => 476 + p - r) = true := by decide +kernel

theorem blocked_0_2_0_6_3 : BlockedFromPrimes spec [(11, 3), (7, 6), (5, 0), (3, 2), (2, 0)] :=
  blocked_of_transport transfer_0_2_0_6_3 blocked_0_0_1_1_0

private theorem transfer_0_2_2_4_7 : TransportOK spec [(11, 0), (7, 1), (5, 1), (3, 0), (2, 0)] [(11, 7), (7, 4), (5, 2), (3, 2), (2, 0)]
    (fun n => n - 4) (fun _p r => r + 4) = true := by decide +kernel

theorem blocked_0_2_2_4_7 : BlockedFromPrimes spec [(11, 7), (7, 4), (5, 2), (3, 2), (2, 0)] :=
  blocked_of_transport transfer_0_2_2_4_7 blocked_0_0_1_1_0

end Fleet687.Exact157.W9061615

#print axioms Fleet687.Exact157.W9061615.blocked_0_0_4_3_7
#print axioms Fleet687.Exact157.W9061615.blocked_0_1_2_1_5
#print axioms Fleet687.Exact157.W9061615.blocked_0_1_4_6_9
#print axioms Fleet687.Exact157.W9061615.blocked_0_2_0_6_3
#print axioms Fleet687.Exact157.W9061615.blocked_0_2_2_4_7
