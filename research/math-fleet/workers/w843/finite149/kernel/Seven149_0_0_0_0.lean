prelude
import Transport
import Init.Data.Fin.Lemmas
import P149_0_0_0_0_0_Root
import P149_0_0_0_0_1_Root
import P149_0_0_0_0_2_Root
import P149_0_0_0_0_3_Root
import P149_0_1_1_2_3_Root
import P149_0_0_0_0_5_Root
import P149_0_0_0_0_6_Root
import P149_0_0_0_0_7_Root
import P149_0_0_0_0_8_Root
import P149_0_0_0_0_9_Root
import P149_0_0_1_6_5_Root

namespace Fleet687.Exact149

open Fleet687.Weighted

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem transfer_0_0_0_0_4 : TransportOK spec [(11, 3), (7, 2), (5, 1), (3, 1), (2, 0)] [(11, 4), (7, 0), (5, 0), (3, 0), (2, 0)]
    (fun n => 436 - n) (fun p r => 436 + p - r) = true := by decide +kernel

theorem blocked_0_0_0_0_4 : BlockedFromPrimes spec [(11, 4), (7, 0), (5, 0), (3, 0), (2, 0)] :=
  blocked_of_transport transfer_0_0_0_0_4 blocked_0_1_1_2_3

theorem transfer_0_0_0_0_10 : TransportOK spec [(11, 5), (7, 6), (5, 1), (3, 0), (2, 0)] [(11, 10), (7, 0), (5, 0), (3, 0), (2, 0)]
    (fun n => n - 6) (fun _p r => r + 6) = true := by decide +kernel

theorem blocked_0_0_0_0_10 : BlockedFromPrimes spec [(11, 10), (7, 0), (5, 0), (3, 0), (2, 0)] :=
  blocked_of_transport transfer_0_0_0_0_10 blocked_0_0_1_6_5

theorem blocked_0_0_0_0 : BlockedFromPrimes spec [(7, 0), (5, 0), (3, 0), (2, 0)] :=
  blockedFromPrimes_of_all_residues [(7, 0), (5, 0), (3, 0), (2, 0)] 11 (by decide)
    (Fin.cases blocked_0_0_0_0_0 (Fin.cases blocked_0_0_0_0_1 (Fin.cases blocked_0_0_0_0_2 (Fin.cases blocked_0_0_0_0_3 (Fin.cases blocked_0_0_0_0_4 (Fin.cases blocked_0_0_0_0_5 (Fin.cases blocked_0_0_0_0_6 (Fin.cases blocked_0_0_0_0_7 (Fin.cases blocked_0_0_0_0_8 (Fin.cases blocked_0_0_0_0_9 (Fin.cases blocked_0_0_0_0_10 (fun i : Fin 0 => Fin.elim0 i))))))))))))


end Fleet687.Exact149
#print axioms Fleet687.Exact149.transfer_0_0_0_0_4
#print axioms Fleet687.Exact149.blocked_0_0_0_0_4
#print axioms Fleet687.Exact149.transfer_0_0_0_0_10
#print axioms Fleet687.Exact149.blocked_0_0_0_0_10
#print axioms Fleet687.Exact149.blocked_0_0_0_0
