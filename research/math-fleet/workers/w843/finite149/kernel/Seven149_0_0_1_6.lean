prelude
import Transport
import Init.Data.Fin.Lemmas
import P149_0_0_1_6_0_Root
import P149_0_0_1_6_1_Root
import P149_0_0_1_6_4_Root
import P149_0_0_1_6_5_Root
import P149_0_0_0_0_2_Root
import P149_0_0_1_6_7_Root

namespace Fleet687.Exact149

open Fleet687.Weighted

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem transfer_0_0_1_6_2 : TransportOK spec [(11, 1), (7, 6), (5, 1), (3, 0), (2, 0)] [(11, 2), (7, 6), (5, 1), (3, 0), (2, 0)]
    (fun n => 432 - n) (fun p r => 432 + p - r) = true := by decide +kernel

theorem blocked_0_0_1_6_2 : BlockedFromPrimes spec [(11, 2), (7, 6), (5, 1), (3, 0), (2, 0)] :=
  blocked_of_transport transfer_0_0_1_6_2 blocked_0_0_1_6_1

theorem transfer_0_0_1_6_3 : TransportOK spec [(11, 0), (7, 6), (5, 1), (3, 0), (2, 0)] [(11, 3), (7, 6), (5, 1), (3, 0), (2, 0)]
    (fun n => 432 - n) (fun p r => 432 + p - r) = true := by decide +kernel

theorem blocked_0_0_1_6_3 : BlockedFromPrimes spec [(11, 3), (7, 6), (5, 1), (3, 0), (2, 0)] :=
  blocked_of_transport transfer_0_0_1_6_3 blocked_0_0_1_6_0

theorem transfer_0_0_1_6_6 : TransportOK spec [(11, 2), (7, 0), (5, 0), (3, 0), (2, 0)] [(11, 6), (7, 6), (5, 1), (3, 0), (2, 0)]
    (fun n => 426 - n) (fun p r => 426 + p - r) = true := by decide +kernel

theorem blocked_0_0_1_6_6 : BlockedFromPrimes spec [(11, 6), (7, 6), (5, 1), (3, 0), (2, 0)] :=
  blocked_of_transport transfer_0_0_1_6_6 blocked_0_0_0_0_2

theorem transfer_0_0_1_6_8 : TransportOK spec [(11, 2), (7, 0), (5, 0), (3, 0), (2, 0)] [(11, 8), (7, 6), (5, 1), (3, 0), (2, 0)]
    (fun n => n + 6) (fun p r => r + p - 6 % p) = true := by decide +kernel

theorem blocked_0_0_1_6_8 : BlockedFromPrimes spec [(11, 8), (7, 6), (5, 1), (3, 0), (2, 0)] :=
  blocked_of_transport transfer_0_0_1_6_8 blocked_0_0_0_0_2

theorem transfer_0_0_1_6_9 : TransportOK spec [(11, 5), (7, 6), (5, 1), (3, 0), (2, 0)] [(11, 9), (7, 6), (5, 1), (3, 0), (2, 0)]
    (fun n => 432 - n) (fun p r => 432 + p - r) = true := by decide +kernel

theorem blocked_0_0_1_6_9 : BlockedFromPrimes spec [(11, 9), (7, 6), (5, 1), (3, 0), (2, 0)] :=
  blocked_of_transport transfer_0_0_1_6_9 blocked_0_0_1_6_5

theorem transfer_0_0_1_6_10 : TransportOK spec [(11, 4), (7, 6), (5, 1), (3, 0), (2, 0)] [(11, 10), (7, 6), (5, 1), (3, 0), (2, 0)]
    (fun n => 432 - n) (fun p r => 432 + p - r) = true := by decide +kernel

theorem blocked_0_0_1_6_10 : BlockedFromPrimes spec [(11, 10), (7, 6), (5, 1), (3, 0), (2, 0)] :=
  blocked_of_transport transfer_0_0_1_6_10 blocked_0_0_1_6_4

theorem blocked_0_0_1_6 : BlockedFromPrimes spec [(7, 6), (5, 1), (3, 0), (2, 0)] :=
  blockedFromPrimes_of_all_residues [(7, 6), (5, 1), (3, 0), (2, 0)] 11 (by decide)
    (Fin.cases blocked_0_0_1_6_0 (Fin.cases blocked_0_0_1_6_1 (Fin.cases blocked_0_0_1_6_2 (Fin.cases blocked_0_0_1_6_3 (Fin.cases blocked_0_0_1_6_4 (Fin.cases blocked_0_0_1_6_5 (Fin.cases blocked_0_0_1_6_6 (Fin.cases blocked_0_0_1_6_7 (Fin.cases blocked_0_0_1_6_8 (Fin.cases blocked_0_0_1_6_9 (Fin.cases blocked_0_0_1_6_10 (fun i : Fin 0 => Fin.elim0 i))))))))))))


end Fleet687.Exact149
#print axioms Fleet687.Exact149.transfer_0_0_1_6_2
#print axioms Fleet687.Exact149.blocked_0_0_1_6_2
#print axioms Fleet687.Exact149.transfer_0_0_1_6_3
#print axioms Fleet687.Exact149.blocked_0_0_1_6_3
#print axioms Fleet687.Exact149.transfer_0_0_1_6_6
#print axioms Fleet687.Exact149.blocked_0_0_1_6_6
#print axioms Fleet687.Exact149.transfer_0_0_1_6_8
#print axioms Fleet687.Exact149.blocked_0_0_1_6_8
#print axioms Fleet687.Exact149.transfer_0_0_1_6_9
#print axioms Fleet687.Exact149.blocked_0_0_1_6_9
#print axioms Fleet687.Exact149.transfer_0_0_1_6_10
#print axioms Fleet687.Exact149.blocked_0_0_1_6_10
#print axioms Fleet687.Exact149.blocked_0_0_1_6
