prelude
import Transport
import Profile_0_0_0_1_3

namespace Fleet687.Exact157.W9061615
open Fleet687.Weighted

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem transfer_0_0_0_3_4 : TransportOK spec [(11, 3), (7, 1), (5, 0), (3, 0), (2, 0)] [(11, 4), (7, 3), (5, 0), (3, 0), (2, 0)]
    (fun n => 480 - n) (fun p r => 480 + p - r) = true := by decide +kernel

theorem blocked_0_0_0_3_4 : BlockedFromPrimes spec [(11, 4), (7, 3), (5, 0), (3, 0), (2, 0)] :=
  blocked_of_transport transfer_0_0_0_3_4 blocked_0_0_0_1_3

private theorem transfer_0_0_4_2_8 : TransportOK spec [(11, 3), (7, 1), (5, 0), (3, 0), (2, 0)] [(11, 8), (7, 2), (5, 4), (3, 0), (2, 0)]
    (fun n => n - 6) (fun _p r => r + 6) = true := by decide +kernel

theorem blocked_0_0_4_2_8 : BlockedFromPrimes spec [(11, 8), (7, 2), (5, 4), (3, 0), (2, 0)] :=
  blocked_of_transport transfer_0_0_4_2_8 blocked_0_0_0_1_3

private theorem transfer_0_0_4_4_9 : TransportOK spec [(11, 3), (7, 1), (5, 0), (3, 0), (2, 0)] [(11, 9), (7, 4), (5, 4), (3, 0), (2, 0)]
    (fun n => 474 - n) (fun p r => 474 + p - r) = true := by decide +kernel

theorem blocked_0_0_4_4_9 : BlockedFromPrimes spec [(11, 9), (7, 4), (5, 4), (3, 0), (2, 0)] :=
  blocked_of_transport transfer_0_0_4_4_9 blocked_0_0_0_1_3

private theorem transfer_0_1_3_1_2 : TransportOK spec [(11, 3), (7, 1), (5, 0), (3, 0), (2, 0)] [(11, 2), (7, 1), (5, 3), (3, 1), (2, 0)]
    (fun n => 478 - n) (fun p r => 478 + p - r) = true := by decide +kernel

theorem blocked_0_1_3_1_2 : BlockedFromPrimes spec [(11, 2), (7, 1), (5, 3), (3, 1), (2, 0)] :=
  blocked_of_transport transfer_0_1_3_1_2 blocked_0_0_0_1_3

private theorem transfer_0_1_3_6_1 : TransportOK spec [(11, 3), (7, 1), (5, 0), (3, 0), (2, 0)] [(11, 1), (7, 6), (5, 3), (3, 1), (2, 0)]
    (fun n => n - 2) (fun _p r => r + 2) = true := by decide +kernel

theorem blocked_0_1_3_6_1 : BlockedFromPrimes spec [(11, 1), (7, 6), (5, 3), (3, 1), (2, 0)] :=
  blocked_of_transport transfer_0_1_3_6_1 blocked_0_0_0_1_3

private theorem transfer_0_2_1_4_10 : TransportOK spec [(11, 3), (7, 1), (5, 0), (3, 0), (2, 0)] [(11, 10), (7, 4), (5, 1), (3, 2), (2, 0)]
    (fun n => n - 4) (fun _p r => r + 4) = true := by decide +kernel

theorem blocked_0_2_1_4_10 : BlockedFromPrimes spec [(11, 10), (7, 4), (5, 1), (3, 2), (2, 0)] :=
  blocked_of_transport transfer_0_2_1_4_10 blocked_0_0_0_1_3

private theorem transfer_0_2_1_6_0 : TransportOK spec [(11, 3), (7, 1), (5, 0), (3, 0), (2, 0)] [(11, 0), (7, 6), (5, 1), (3, 2), (2, 0)]
    (fun n => 476 - n) (fun p r => 476 + p - r) = true := by decide +kernel

theorem blocked_0_2_1_6_0 : BlockedFromPrimes spec [(11, 0), (7, 6), (5, 1), (3, 2), (2, 0)] :=
  blocked_of_transport transfer_0_2_1_6_0 blocked_0_0_0_1_3

private theorem transfer_0_2_2_3_5 : TransportOK spec [(11, 3), (7, 1), (5, 0), (3, 0), (2, 0)] [(11, 5), (7, 3), (5, 2), (3, 2), (2, 0)]
    (fun n => n + 2) (fun p r => r + p - 2 % p) = true := by decide +kernel

theorem blocked_0_2_2_3_5 : BlockedFromPrimes spec [(11, 5), (7, 3), (5, 2), (3, 2), (2, 0)] :=
  blocked_of_transport transfer_0_2_2_3_5 blocked_0_0_0_1_3

private theorem transfer_0_2_2_5_6 : TransportOK spec [(11, 3), (7, 1), (5, 0), (3, 0), (2, 0)] [(11, 6), (7, 5), (5, 2), (3, 2), (2, 0)]
    (fun n => 482 - n) (fun p r => 482 + p - r) = true := by decide +kernel

theorem blocked_0_2_2_5_6 : BlockedFromPrimes spec [(11, 6), (7, 5), (5, 2), (3, 2), (2, 0)] :=
  blocked_of_transport transfer_0_2_2_5_6 blocked_0_0_0_1_3

end Fleet687.Exact157.W9061615

#print axioms Fleet687.Exact157.W9061615.blocked_0_0_0_3_4
#print axioms Fleet687.Exact157.W9061615.blocked_0_0_4_2_8
#print axioms Fleet687.Exact157.W9061615.blocked_0_0_4_4_9
#print axioms Fleet687.Exact157.W9061615.blocked_0_1_3_1_2
#print axioms Fleet687.Exact157.W9061615.blocked_0_1_3_6_1
#print axioms Fleet687.Exact157.W9061615.blocked_0_2_1_4_10
#print axioms Fleet687.Exact157.W9061615.blocked_0_2_1_6_0
#print axioms Fleet687.Exact157.W9061615.blocked_0_2_2_3_5
#print axioms Fleet687.Exact157.W9061615.blocked_0_2_2_5_6
