prelude
import Transport
import Profile_0_0_1_1_8

namespace Fleet687.Exact157.W9061615
open Fleet687.Weighted

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem transfer_0_0_4_3_10 : TransportOK spec [(11, 8), (7, 1), (5, 1), (3, 0), (2, 0)] [(11, 10), (7, 3), (5, 4), (3, 0), (2, 0)]
    (fun n => 480 - n) (fun p r => 480 + p - r) = true := by decide +kernel

theorem blocked_0_0_4_3_10 : BlockedFromPrimes spec [(11, 10), (7, 3), (5, 4), (3, 0), (2, 0)] :=
  blocked_of_transport transfer_0_0_4_3_10 blocked_0_0_1_1_8

private theorem transfer_0_1_2_1_8 : TransportOK spec [(11, 8), (7, 1), (5, 1), (3, 0), (2, 0)] [(11, 8), (7, 1), (5, 2), (3, 1), (2, 0)]
    (fun n => 478 - n) (fun p r => 478 + p - r) = true := by decide +kernel

theorem blocked_0_1_2_1_8 : BlockedFromPrimes spec [(11, 8), (7, 1), (5, 2), (3, 1), (2, 0)] :=
  blocked_of_transport transfer_0_1_2_1_8 blocked_0_0_1_1_8

private theorem transfer_0_1_4_6_6 : TransportOK spec [(11, 8), (7, 1), (5, 1), (3, 0), (2, 0)] [(11, 6), (7, 6), (5, 4), (3, 1), (2, 0)]
    (fun n => n - 2) (fun _p r => r + 2) = true := by decide +kernel

theorem blocked_0_1_4_6_6 : BlockedFromPrimes spec [(11, 6), (7, 6), (5, 4), (3, 1), (2, 0)] :=
  blocked_of_transport transfer_0_1_4_6_6 blocked_0_0_1_1_8

private theorem transfer_0_2_0_6_6 : TransportOK spec [(11, 8), (7, 1), (5, 1), (3, 0), (2, 0)] [(11, 6), (7, 6), (5, 0), (3, 2), (2, 0)]
    (fun n => 476 - n) (fun p r => 476 + p - r) = true := by decide +kernel

theorem blocked_0_2_0_6_6 : BlockedFromPrimes spec [(11, 6), (7, 6), (5, 0), (3, 2), (2, 0)] :=
  blocked_of_transport transfer_0_2_0_6_6 blocked_0_0_1_1_8

private theorem transfer_0_2_2_4_4 : TransportOK spec [(11, 8), (7, 1), (5, 1), (3, 0), (2, 0)] [(11, 4), (7, 4), (5, 2), (3, 2), (2, 0)]
    (fun n => n - 4) (fun _p r => r + 4) = true := by decide +kernel

theorem blocked_0_2_2_4_4 : BlockedFromPrimes spec [(11, 4), (7, 4), (5, 2), (3, 2), (2, 0)] :=
  blocked_of_transport transfer_0_2_2_4_4 blocked_0_0_1_1_8

end Fleet687.Exact157.W9061615

#print axioms Fleet687.Exact157.W9061615.blocked_0_0_4_3_10
#print axioms Fleet687.Exact157.W9061615.blocked_0_1_2_1_8
#print axioms Fleet687.Exact157.W9061615.blocked_0_1_4_6_6
#print axioms Fleet687.Exact157.W9061615.blocked_0_2_0_6_6
#print axioms Fleet687.Exact157.W9061615.blocked_0_2_2_4_4
