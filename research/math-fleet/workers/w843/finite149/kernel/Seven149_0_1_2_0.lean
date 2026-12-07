prelude
import Transport
import Init.Data.Fin.Lemmas
import P149_0_1_2_0_0_Root
import P149_0_1_2_0_1_Root
import P149_0_1_2_0_2_Root
import P149_0_0_0_1_7_Root
import P149_0_1_2_0_7_Root
import P149_0_1_2_0_8_Root

namespace Fleet687.Exact149

open Fleet687.Weighted

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem transfer_0_1_2_0_3 : TransportOK spec [(11, 2), (7, 0), (5, 2), (3, 1), (2, 0)] [(11, 3), (7, 0), (5, 2), (3, 1), (2, 0)]
    (fun n => 434 - n) (fun p r => 434 + p - r) = true := by decide +kernel

theorem blocked_0_1_2_0_3 : BlockedFromPrimes spec [(11, 3), (7, 0), (5, 2), (3, 1), (2, 0)] :=
  blocked_of_transport transfer_0_1_2_0_3 blocked_0_1_2_0_2

theorem transfer_0_1_2_0_4 : TransportOK spec [(11, 1), (7, 0), (5, 2), (3, 1), (2, 0)] [(11, 4), (7, 0), (5, 2), (3, 1), (2, 0)]
    (fun n => 434 - n) (fun p r => 434 + p - r) = true := by decide +kernel

theorem blocked_0_1_2_0_4 : BlockedFromPrimes spec [(11, 4), (7, 0), (5, 2), (3, 1), (2, 0)] :=
  blocked_of_transport transfer_0_1_2_0_4 blocked_0_1_2_0_1

theorem transfer_0_1_2_0_5 : TransportOK spec [(11, 0), (7, 0), (5, 2), (3, 1), (2, 0)] [(11, 5), (7, 0), (5, 2), (3, 1), (2, 0)]
    (fun n => 434 - n) (fun p r => 434 + p - r) = true := by decide +kernel

theorem blocked_0_1_2_0_5 : BlockedFromPrimes spec [(11, 5), (7, 0), (5, 2), (3, 1), (2, 0)] :=
  blocked_of_transport transfer_0_1_2_0_5 blocked_0_1_2_0_0

theorem transfer_0_1_2_0_6 : TransportOK spec [(11, 7), (7, 1), (5, 0), (3, 0), (2, 0)] [(11, 6), (7, 0), (5, 2), (3, 1), (2, 0)]
    (fun n => 442 - n) (fun p r => 442 + p - r) = true := by decide +kernel

theorem blocked_0_1_2_0_6 : BlockedFromPrimes spec [(11, 6), (7, 0), (5, 2), (3, 1), (2, 0)] :=
  blocked_of_transport transfer_0_1_2_0_6 blocked_0_0_0_1_7

theorem transfer_0_1_2_0_9 : TransportOK spec [(11, 7), (7, 0), (5, 2), (3, 1), (2, 0)] [(11, 9), (7, 0), (5, 2), (3, 1), (2, 0)]
    (fun n => 434 - n) (fun p r => 434 + p - r) = true := by decide +kernel

theorem blocked_0_1_2_0_9 : BlockedFromPrimes spec [(11, 9), (7, 0), (5, 2), (3, 1), (2, 0)] :=
  blocked_of_transport transfer_0_1_2_0_9 blocked_0_1_2_0_7

theorem transfer_0_1_2_0_10 : TransportOK spec [(11, 7), (7, 1), (5, 0), (3, 0), (2, 0)] [(11, 10), (7, 0), (5, 2), (3, 1), (2, 0)]
    (fun n => n - 8) (fun _p r => r + 8) = true := by decide +kernel

theorem blocked_0_1_2_0_10 : BlockedFromPrimes spec [(11, 10), (7, 0), (5, 2), (3, 1), (2, 0)] :=
  blocked_of_transport transfer_0_1_2_0_10 blocked_0_0_0_1_7

theorem blocked_0_1_2_0 : BlockedFromPrimes spec [(7, 0), (5, 2), (3, 1), (2, 0)] :=
  blockedFromPrimes_of_all_residues [(7, 0), (5, 2), (3, 1), (2, 0)] 11 (by decide)
    (Fin.cases blocked_0_1_2_0_0 (Fin.cases blocked_0_1_2_0_1 (Fin.cases blocked_0_1_2_0_2 (Fin.cases blocked_0_1_2_0_3 (Fin.cases blocked_0_1_2_0_4 (Fin.cases blocked_0_1_2_0_5 (Fin.cases blocked_0_1_2_0_6 (Fin.cases blocked_0_1_2_0_7 (Fin.cases blocked_0_1_2_0_8 (Fin.cases blocked_0_1_2_0_9 (Fin.cases blocked_0_1_2_0_10 (fun i : Fin 0 => Fin.elim0 i))))))))))))


end Fleet687.Exact149
#print axioms Fleet687.Exact149.transfer_0_1_2_0_3
#print axioms Fleet687.Exact149.blocked_0_1_2_0_3
#print axioms Fleet687.Exact149.transfer_0_1_2_0_4
#print axioms Fleet687.Exact149.blocked_0_1_2_0_4
#print axioms Fleet687.Exact149.transfer_0_1_2_0_5
#print axioms Fleet687.Exact149.blocked_0_1_2_0_5
#print axioms Fleet687.Exact149.transfer_0_1_2_0_6
#print axioms Fleet687.Exact149.blocked_0_1_2_0_6
#print axioms Fleet687.Exact149.transfer_0_1_2_0_9
#print axioms Fleet687.Exact149.blocked_0_1_2_0_9
#print axioms Fleet687.Exact149.transfer_0_1_2_0_10
#print axioms Fleet687.Exact149.blocked_0_1_2_0_10
#print axioms Fleet687.Exact149.blocked_0_1_2_0
