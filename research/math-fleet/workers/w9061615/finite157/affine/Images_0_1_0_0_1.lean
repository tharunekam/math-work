prelude
import Transport
import Profile_0_1_0_0_1

namespace Fleet687.Exact157.W9061615
open Fleet687.Weighted

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem transfer_0_0_2_2_3 : TransportOK spec [(11, 1), (7, 0), (5, 0), (3, 1), (2, 0)] [(11, 3), (7, 2), (5, 2), (3, 0), (2, 0)]
    (fun n => n + 2) (fun p r => r + p - 2 % p) = true := by decide +kernel

theorem blocked_0_0_2_2_3 : BlockedFromPrimes spec [(11, 3), (7, 2), (5, 2), (3, 0), (2, 0)] :=
  blocked_of_transport transfer_0_0_2_2_3 blocked_0_1_0_0_1

private theorem transfer_0_0_3_2_4 : TransportOK spec [(11, 1), (7, 0), (5, 0), (3, 1), (2, 0)] [(11, 4), (7, 2), (5, 3), (3, 0), (2, 0)]
    (fun n => 478 - n) (fun p r => 478 + p - r) = true := by decide +kernel

theorem blocked_0_0_3_2_4 : BlockedFromPrimes spec [(11, 4), (7, 2), (5, 3), (3, 0), (2, 0)] :=
  blocked_of_transport transfer_0_0_3_2_4 blocked_0_1_0_0_1

private theorem transfer_0_1_1_0_2 : TransportOK spec [(11, 1), (7, 0), (5, 0), (3, 1), (2, 0)] [(11, 2), (7, 0), (5, 1), (3, 1), (2, 0)]
    (fun n => 476 - n) (fun p r => 476 + p - r) = true := by decide +kernel

theorem blocked_0_1_1_0_2 : BlockedFromPrimes spec [(11, 2), (7, 0), (5, 1), (3, 1), (2, 0)] :=
  blocked_of_transport transfer_0_1_1_0_2 blocked_0_1_0_0_1

private theorem transfer_0_2_3_5_10 : TransportOK spec [(11, 1), (7, 0), (5, 0), (3, 1), (2, 0)] [(11, 10), (7, 5), (5, 3), (3, 2), (2, 0)]
    (fun n => n - 2) (fun _p r => r + 2) = true := by decide +kernel

theorem blocked_0_2_3_5_10 : BlockedFromPrimes spec [(11, 10), (7, 5), (5, 3), (3, 2), (2, 0)] :=
  blocked_of_transport transfer_0_2_3_5_10 blocked_0_1_0_0_1

private theorem transfer_0_2_4_5_0 : TransportOK spec [(11, 1), (7, 0), (5, 0), (3, 1), (2, 0)] [(11, 0), (7, 5), (5, 4), (3, 2), (2, 0)]
    (fun n => 474 - n) (fun p r => 474 + p - r) = true := by decide +kernel

theorem blocked_0_2_4_5_0 : BlockedFromPrimes spec [(11, 0), (7, 5), (5, 4), (3, 2), (2, 0)] :=
  blocked_of_transport transfer_0_2_4_5_0 blocked_0_1_0_0_1

end Fleet687.Exact157.W9061615

#print axioms Fleet687.Exact157.W9061615.blocked_0_0_2_2_3
#print axioms Fleet687.Exact157.W9061615.blocked_0_0_3_2_4
#print axioms Fleet687.Exact157.W9061615.blocked_0_1_1_0_2
#print axioms Fleet687.Exact157.W9061615.blocked_0_2_3_5_10
#print axioms Fleet687.Exact157.W9061615.blocked_0_2_4_5_0
