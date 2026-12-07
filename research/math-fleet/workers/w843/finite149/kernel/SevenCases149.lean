prelude
import Init.Data.Fin.Lemmas
import SevenMove149_00
import SevenMove149_01
import SevenMove149_02
import SevenMove149_03
import SevenMove149_04
import SevenMove149_05
import SevenMove149_06
import SevenMove149_07
import SevenMove149_08
import SevenMove149_09

namespace Fleet687.Exact149

open Fleet687.Weighted

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- An obstruction in each of the nineteen source classes rules out every even-normalized residue cover. -/
theorem even_of_sources
    (blocked_0_0_0 : BlockedFromPrimes spec [(7, 0), (5, 0), (3, 0), (2, 0)])
    (blocked_0_0_1 : BlockedFromPrimes spec [(7, 1), (5, 0), (3, 0), (2, 0)])
    (blocked_0_0_2 : BlockedFromPrimes spec [(7, 2), (5, 0), (3, 0), (2, 0)])
    (blocked_0_0_3 : BlockedFromPrimes spec [(7, 3), (5, 0), (3, 0), (2, 0)])
    (blocked_0_0_4 : BlockedFromPrimes spec [(7, 4), (5, 0), (3, 0), (2, 0)])
    (blocked_0_0_5 : BlockedFromPrimes spec [(7, 5), (5, 0), (3, 0), (2, 0)])
    (blocked_0_1_0 : BlockedFromPrimes spec [(7, 0), (5, 1), (3, 0), (2, 0)])
    (blocked_0_1_1 : BlockedFromPrimes spec [(7, 1), (5, 1), (3, 0), (2, 0)])
    (blocked_0_1_2 : BlockedFromPrimes spec [(7, 2), (5, 1), (3, 0), (2, 0)])
    (blocked_0_1_6 : BlockedFromPrimes spec [(7, 6), (5, 1), (3, 0), (2, 0)])
    (blocked_0_3_1 : BlockedFromPrimes spec [(7, 1), (5, 3), (3, 0), (2, 0)])
    (blocked_1_1_0 : BlockedFromPrimes spec [(7, 0), (5, 1), (3, 1), (2, 0)])
    (blocked_1_1_2 : BlockedFromPrimes spec [(7, 2), (5, 1), (3, 1), (2, 0)])
    (blocked_1_1_3 : BlockedFromPrimes spec [(7, 3), (5, 1), (3, 1), (2, 0)])
    (blocked_1_1_4 : BlockedFromPrimes spec [(7, 4), (5, 1), (3, 1), (2, 0)])
    (blocked_1_1_5 : BlockedFromPrimes spec [(7, 5), (5, 1), (3, 1), (2, 0)])
    (blocked_1_2_0 : BlockedFromPrimes spec [(7, 0), (5, 2), (3, 1), (2, 0)])
    (blocked_1_2_2 : BlockedFromPrimes spec [(7, 2), (5, 2), (3, 1), (2, 0)])
    (blocked_1_2_3 : BlockedFromPrimes spec [(7, 3), (5, 2), (3, 1), (2, 0)])
    : BlockedFromPrimes spec [(2, 0)] := by
  have blocked_0_0_6 : BlockedFromPrimes spec [(7, 6), (5, 0), (3, 0), (2, 0)] :=
    blocked_of_transport transfer_0_0_6 blocked_0_1_0
  have blocked_0_1_3 : BlockedFromPrimes spec [(7, 3), (5, 1), (3, 0), (2, 0)] :=
    blocked_of_transport transfer_0_1_3 blocked_0_1_2
  have blocked_0_1_4 : BlockedFromPrimes spec [(7, 4), (5, 1), (3, 0), (2, 0)] :=
    blocked_of_transport transfer_0_1_4 blocked_0_1_1
  have blocked_0_1_5 : BlockedFromPrimes spec [(7, 5), (5, 1), (3, 0), (2, 0)] :=
    blocked_of_transport transfer_0_1_5 blocked_0_1_0
  have blocked_0_2_0 : BlockedFromPrimes spec [(7, 0), (5, 2), (3, 0), (2, 0)] :=
    blocked_of_transport transfer_0_2_0 blocked_0_0_5
  have blocked_0_2_1 : BlockedFromPrimes spec [(7, 1), (5, 2), (3, 0), (2, 0)] :=
    blocked_of_transport transfer_0_2_1 blocked_0_0_4
  have blocked_0_2_2 : BlockedFromPrimes spec [(7, 2), (5, 2), (3, 0), (2, 0)] :=
    blocked_of_transport transfer_0_2_2 blocked_0_0_3
  have blocked_0_2_3 : BlockedFromPrimes spec [(7, 3), (5, 2), (3, 0), (2, 0)] :=
    blocked_of_transport transfer_0_2_3 blocked_0_0_2
  have blocked_0_2_4 : BlockedFromPrimes spec [(7, 4), (5, 2), (3, 0), (2, 0)] :=
    blocked_of_transport transfer_0_2_4 blocked_0_0_1
  have blocked_0_2_5 : BlockedFromPrimes spec [(7, 5), (5, 2), (3, 0), (2, 0)] :=
    blocked_of_transport transfer_0_2_5 blocked_0_0_0
  have blocked_0_2_6 : BlockedFromPrimes spec [(7, 6), (5, 2), (3, 0), (2, 0)] :=
    blocked_of_transport transfer_0_2_6 blocked_0_1_0
  have blocked_0_3_0 : BlockedFromPrimes spec [(7, 0), (5, 3), (3, 0), (2, 0)] :=
    blocked_of_transport transfer_0_3_0 blocked_1_1_5
  have blocked_0_3_2 : BlockedFromPrimes spec [(7, 2), (5, 3), (3, 0), (2, 0)] :=
    blocked_of_transport transfer_0_3_2 blocked_1_1_0
  have blocked_0_3_3 : BlockedFromPrimes spec [(7, 3), (5, 3), (3, 0), (2, 0)] :=
    blocked_of_transport transfer_0_3_3 blocked_0_0_1
  have blocked_0_3_4 : BlockedFromPrimes spec [(7, 4), (5, 3), (3, 0), (2, 0)] :=
    blocked_of_transport transfer_0_3_4 blocked_1_1_2
  have blocked_0_3_5 : BlockedFromPrimes spec [(7, 5), (5, 3), (3, 0), (2, 0)] :=
    blocked_of_transport transfer_0_3_5 blocked_1_1_3
  have blocked_0_3_6 : BlockedFromPrimes spec [(7, 6), (5, 3), (3, 0), (2, 0)] :=
    blocked_of_transport transfer_0_3_6 blocked_1_1_4
  have blocked_0_4_0 : BlockedFromPrimes spec [(7, 0), (5, 4), (3, 0), (2, 0)] :=
    blocked_of_transport transfer_0_4_0 blocked_1_1_3
  have blocked_0_4_1 : BlockedFromPrimes spec [(7, 1), (5, 4), (3, 0), (2, 0)] :=
    blocked_of_transport transfer_0_4_1 blocked_1_1_2
  have blocked_0_4_2 : BlockedFromPrimes spec [(7, 2), (5, 4), (3, 0), (2, 0)] :=
    blocked_of_transport transfer_0_4_2 blocked_0_0_1
  have blocked_0_4_3 : BlockedFromPrimes spec [(7, 3), (5, 4), (3, 0), (2, 0)] :=
    blocked_of_transport transfer_0_4_3 blocked_1_1_0
  have blocked_0_4_4 : BlockedFromPrimes spec [(7, 4), (5, 4), (3, 0), (2, 0)] :=
    blocked_of_transport transfer_0_4_4 blocked_0_3_1
  have blocked_0_4_5 : BlockedFromPrimes spec [(7, 5), (5, 4), (3, 0), (2, 0)] :=
    blocked_of_transport transfer_0_4_5 blocked_1_1_5
  have blocked_0_4_6 : BlockedFromPrimes spec [(7, 6), (5, 4), (3, 0), (2, 0)] :=
    blocked_of_transport transfer_0_4_6 blocked_1_1_4
  have blocked_1_0_0 : BlockedFromPrimes spec [(7, 0), (5, 0), (3, 1), (2, 0)] :=
    blocked_of_transport transfer_1_0_0 blocked_0_1_2
  have blocked_1_0_1 : BlockedFromPrimes spec [(7, 1), (5, 0), (3, 1), (2, 0)] :=
    blocked_of_transport transfer_1_0_1 blocked_0_1_1
  have blocked_1_0_2 : BlockedFromPrimes spec [(7, 2), (5, 0), (3, 1), (2, 0)] :=
    blocked_of_transport transfer_1_0_2 blocked_0_1_0
  have blocked_1_0_3 : BlockedFromPrimes spec [(7, 3), (5, 0), (3, 1), (2, 0)] :=
    blocked_of_transport transfer_1_0_3 blocked_0_1_6
  have blocked_1_0_4 : BlockedFromPrimes spec [(7, 4), (5, 0), (3, 1), (2, 0)] :=
    blocked_of_transport transfer_1_0_4 blocked_0_1_0
  have blocked_1_0_5 : BlockedFromPrimes spec [(7, 5), (5, 0), (3, 1), (2, 0)] :=
    blocked_of_transport transfer_1_0_5 blocked_0_1_1
  have blocked_1_0_6 : BlockedFromPrimes spec [(7, 6), (5, 0), (3, 1), (2, 0)] :=
    blocked_of_transport transfer_1_0_6 blocked_0_0_4
  have blocked_1_1_1 : BlockedFromPrimes spec [(7, 1), (5, 1), (3, 1), (2, 0)] :=
    blocked_of_transport transfer_1_1_1 blocked_0_0_1
  have blocked_1_1_6 : BlockedFromPrimes spec [(7, 6), (5, 1), (3, 1), (2, 0)] :=
    blocked_of_transport transfer_1_1_6 blocked_0_3_1
  have blocked_1_2_1 : BlockedFromPrimes spec [(7, 1), (5, 2), (3, 1), (2, 0)] :=
    blocked_of_transport transfer_1_2_1 blocked_1_1_2
  have blocked_1_2_4 : BlockedFromPrimes spec [(7, 4), (5, 2), (3, 1), (2, 0)] :=
    blocked_of_transport transfer_1_2_4 blocked_1_2_3
  have blocked_1_2_5 : BlockedFromPrimes spec [(7, 5), (5, 2), (3, 1), (2, 0)] :=
    blocked_of_transport transfer_1_2_5 blocked_1_2_2
  have blocked_1_2_6 : BlockedFromPrimes spec [(7, 6), (5, 2), (3, 1), (2, 0)] :=
    blocked_of_transport transfer_1_2_6 blocked_1_1_2
  have blocked_1_3_0 : BlockedFromPrimes spec [(7, 0), (5, 3), (3, 1), (2, 0)] :=
    blocked_of_transport transfer_1_3_0 blocked_1_1_0
  have blocked_1_3_1 : BlockedFromPrimes spec [(7, 1), (5, 3), (3, 1), (2, 0)] :=
    blocked_of_transport transfer_1_3_1 blocked_0_3_1
  have blocked_1_3_2 : BlockedFromPrimes spec [(7, 2), (5, 3), (3, 1), (2, 0)] :=
    blocked_of_transport transfer_1_3_2 blocked_1_1_5
  have blocked_1_3_3 : BlockedFromPrimes spec [(7, 3), (5, 3), (3, 1), (2, 0)] :=
    blocked_of_transport transfer_1_3_3 blocked_1_1_4
  have blocked_1_3_4 : BlockedFromPrimes spec [(7, 4), (5, 3), (3, 1), (2, 0)] :=
    blocked_of_transport transfer_1_3_4 blocked_1_1_3
  have blocked_1_3_5 : BlockedFromPrimes spec [(7, 5), (5, 3), (3, 1), (2, 0)] :=
    blocked_of_transport transfer_1_3_5 blocked_1_1_2
  have blocked_1_3_6 : BlockedFromPrimes spec [(7, 6), (5, 3), (3, 1), (2, 0)] :=
    blocked_of_transport transfer_1_3_6 blocked_0_0_1
  have blocked_1_4_0 : BlockedFromPrimes spec [(7, 0), (5, 4), (3, 1), (2, 0)] :=
    blocked_of_transport transfer_1_4_0 blocked_0_1_2
  have blocked_1_4_1 : BlockedFromPrimes spec [(7, 1), (5, 4), (3, 1), (2, 0)] :=
    blocked_of_transport transfer_1_4_1 blocked_0_0_4
  have blocked_1_4_2 : BlockedFromPrimes spec [(7, 2), (5, 4), (3, 1), (2, 0)] :=
    blocked_of_transport transfer_1_4_2 blocked_0_1_1
  have blocked_1_4_3 : BlockedFromPrimes spec [(7, 3), (5, 4), (3, 1), (2, 0)] :=
    blocked_of_transport transfer_1_4_3 blocked_0_1_0
  have blocked_1_4_4 : BlockedFromPrimes spec [(7, 4), (5, 4), (3, 1), (2, 0)] :=
    blocked_of_transport transfer_1_4_4 blocked_0_1_6
  have blocked_1_4_5 : BlockedFromPrimes spec [(7, 5), (5, 4), (3, 1), (2, 0)] :=
    blocked_of_transport transfer_1_4_5 blocked_0_1_0
  have blocked_1_4_6 : BlockedFromPrimes spec [(7, 6), (5, 4), (3, 1), (2, 0)] :=
    blocked_of_transport transfer_1_4_6 blocked_0_1_1
  have blocked_2_0_0 : BlockedFromPrimes spec [(7, 0), (5, 0), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_0_0 blocked_1_2_2
  have blocked_2_0_1 : BlockedFromPrimes spec [(7, 1), (5, 0), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_0_1 blocked_1_2_3
  have blocked_2_0_2 : BlockedFromPrimes spec [(7, 2), (5, 0), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_0_2 blocked_1_2_3
  have blocked_2_0_3 : BlockedFromPrimes spec [(7, 3), (5, 0), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_0_3 blocked_1_2_2
  have blocked_2_0_4 : BlockedFromPrimes spec [(7, 4), (5, 0), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_0_4 blocked_1_1_2
  have blocked_2_0_5 : BlockedFromPrimes spec [(7, 5), (5, 0), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_0_5 blocked_1_2_0
  have blocked_2_0_6 : BlockedFromPrimes spec [(7, 6), (5, 0), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_0_6 blocked_1_1_2
  have blocked_2_1_0 : BlockedFromPrimes spec [(7, 0), (5, 1), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_1_0 blocked_1_1_5
  have blocked_2_1_1 : BlockedFromPrimes spec [(7, 1), (5, 1), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_1_1 blocked_1_1_4
  have blocked_2_1_2 : BlockedFromPrimes spec [(7, 2), (5, 1), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_1_2 blocked_1_1_3
  have blocked_2_1_3 : BlockedFromPrimes spec [(7, 3), (5, 1), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_1_3 blocked_1_1_2
  have blocked_2_1_4 : BlockedFromPrimes spec [(7, 4), (5, 1), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_1_4 blocked_0_0_1
  have blocked_2_1_5 : BlockedFromPrimes spec [(7, 5), (5, 1), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_1_5 blocked_1_1_0
  have blocked_2_1_6 : BlockedFromPrimes spec [(7, 6), (5, 1), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_1_6 blocked_0_3_1
  have blocked_2_2_0 : BlockedFromPrimes spec [(7, 0), (5, 2), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_2_0 blocked_0_1_1
  have blocked_2_2_1 : BlockedFromPrimes spec [(7, 1), (5, 2), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_2_1 blocked_0_1_0
  have blocked_2_2_2 : BlockedFromPrimes spec [(7, 2), (5, 2), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_2_2 blocked_0_1_6
  have blocked_2_2_3 : BlockedFromPrimes spec [(7, 3), (5, 2), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_2_3 blocked_0_1_0
  have blocked_2_2_4 : BlockedFromPrimes spec [(7, 4), (5, 2), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_2_4 blocked_0_1_1
  have blocked_2_2_5 : BlockedFromPrimes spec [(7, 5), (5, 2), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_2_5 blocked_0_1_2
  have blocked_2_2_6 : BlockedFromPrimes spec [(7, 6), (5, 2), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_2_6 blocked_0_0_4
  have blocked_2_3_0 : BlockedFromPrimes spec [(7, 0), (5, 3), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_3_0 blocked_0_1_0
  have blocked_2_3_1 : BlockedFromPrimes spec [(7, 1), (5, 3), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_3_1 blocked_0_1_6
  have blocked_2_3_2 : BlockedFromPrimes spec [(7, 2), (5, 3), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_3_2 blocked_0_1_0
  have blocked_2_3_3 : BlockedFromPrimes spec [(7, 3), (5, 3), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_3_3 blocked_0_1_1
  have blocked_2_3_4 : BlockedFromPrimes spec [(7, 4), (5, 3), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_3_4 blocked_0_0_4
  have blocked_2_3_5 : BlockedFromPrimes spec [(7, 5), (5, 3), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_3_5 blocked_0_1_2
  have blocked_2_3_6 : BlockedFromPrimes spec [(7, 6), (5, 3), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_3_6 blocked_0_1_1
  have blocked_2_4_0 : BlockedFromPrimes spec [(7, 0), (5, 4), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_4_0 blocked_1_1_2
  have blocked_2_4_1 : BlockedFromPrimes spec [(7, 1), (5, 4), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_4_1 blocked_1_1_3
  have blocked_2_4_2 : BlockedFromPrimes spec [(7, 2), (5, 4), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_4_2 blocked_1_1_4
  have blocked_2_4_3 : BlockedFromPrimes spec [(7, 3), (5, 4), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_4_3 blocked_1_1_5
  have blocked_2_4_4 : BlockedFromPrimes spec [(7, 4), (5, 4), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_4_4 blocked_0_3_1
  have blocked_2_4_5 : BlockedFromPrimes spec [(7, 5), (5, 4), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_4_5 blocked_1_1_0
  have blocked_2_4_6 : BlockedFromPrimes spec [(7, 6), (5, 4), (3, 2), (2, 0)] :=
    blocked_of_transport transfer_2_4_6 blocked_0_0_1
  have phase_0_0 : BlockedFromPrimes spec [(5, 0), (3, 0), (2, 0)] :=
    blockedFromPrimes_of_all_residues [(5, 0), (3, 0), (2, 0)] 7 (by decide)
      (Fin.cases blocked_0_0_0 (Fin.cases blocked_0_0_1 (Fin.cases blocked_0_0_2 (Fin.cases blocked_0_0_3 (Fin.cases blocked_0_0_4 (Fin.cases blocked_0_0_5 (Fin.cases blocked_0_0_6 (fun i : Fin 0 => Fin.elim0 i))))))))
  have phase_0_1 : BlockedFromPrimes spec [(5, 1), (3, 0), (2, 0)] :=
    blockedFromPrimes_of_all_residues [(5, 1), (3, 0), (2, 0)] 7 (by decide)
      (Fin.cases blocked_0_1_0 (Fin.cases blocked_0_1_1 (Fin.cases blocked_0_1_2 (Fin.cases blocked_0_1_3 (Fin.cases blocked_0_1_4 (Fin.cases blocked_0_1_5 (Fin.cases blocked_0_1_6 (fun i : Fin 0 => Fin.elim0 i))))))))
  have phase_0_2 : BlockedFromPrimes spec [(5, 2), (3, 0), (2, 0)] :=
    blockedFromPrimes_of_all_residues [(5, 2), (3, 0), (2, 0)] 7 (by decide)
      (Fin.cases blocked_0_2_0 (Fin.cases blocked_0_2_1 (Fin.cases blocked_0_2_2 (Fin.cases blocked_0_2_3 (Fin.cases blocked_0_2_4 (Fin.cases blocked_0_2_5 (Fin.cases blocked_0_2_6 (fun i : Fin 0 => Fin.elim0 i))))))))
  have phase_0_3 : BlockedFromPrimes spec [(5, 3), (3, 0), (2, 0)] :=
    blockedFromPrimes_of_all_residues [(5, 3), (3, 0), (2, 0)] 7 (by decide)
      (Fin.cases blocked_0_3_0 (Fin.cases blocked_0_3_1 (Fin.cases blocked_0_3_2 (Fin.cases blocked_0_3_3 (Fin.cases blocked_0_3_4 (Fin.cases blocked_0_3_5 (Fin.cases blocked_0_3_6 (fun i : Fin 0 => Fin.elim0 i))))))))
  have phase_0_4 : BlockedFromPrimes spec [(5, 4), (3, 0), (2, 0)] :=
    blockedFromPrimes_of_all_residues [(5, 4), (3, 0), (2, 0)] 7 (by decide)
      (Fin.cases blocked_0_4_0 (Fin.cases blocked_0_4_1 (Fin.cases blocked_0_4_2 (Fin.cases blocked_0_4_3 (Fin.cases blocked_0_4_4 (Fin.cases blocked_0_4_5 (Fin.cases blocked_0_4_6 (fun i : Fin 0 => Fin.elim0 i))))))))
  have phase_0 : BlockedFromPrimes spec [(3, 0), (2, 0)] :=
    blockedFromPrimes_of_all_residues [(3, 0), (2, 0)] 5 (by decide)
      (Fin.cases phase_0_0 (Fin.cases phase_0_1 (Fin.cases phase_0_2 (Fin.cases phase_0_3 (Fin.cases phase_0_4 (fun i : Fin 0 => Fin.elim0 i))))))
  have phase_1_0 : BlockedFromPrimes spec [(5, 0), (3, 1), (2, 0)] :=
    blockedFromPrimes_of_all_residues [(5, 0), (3, 1), (2, 0)] 7 (by decide)
      (Fin.cases blocked_1_0_0 (Fin.cases blocked_1_0_1 (Fin.cases blocked_1_0_2 (Fin.cases blocked_1_0_3 (Fin.cases blocked_1_0_4 (Fin.cases blocked_1_0_5 (Fin.cases blocked_1_0_6 (fun i : Fin 0 => Fin.elim0 i))))))))
  have phase_1_1 : BlockedFromPrimes spec [(5, 1), (3, 1), (2, 0)] :=
    blockedFromPrimes_of_all_residues [(5, 1), (3, 1), (2, 0)] 7 (by decide)
      (Fin.cases blocked_1_1_0 (Fin.cases blocked_1_1_1 (Fin.cases blocked_1_1_2 (Fin.cases blocked_1_1_3 (Fin.cases blocked_1_1_4 (Fin.cases blocked_1_1_5 (Fin.cases blocked_1_1_6 (fun i : Fin 0 => Fin.elim0 i))))))))
  have phase_1_2 : BlockedFromPrimes spec [(5, 2), (3, 1), (2, 0)] :=
    blockedFromPrimes_of_all_residues [(5, 2), (3, 1), (2, 0)] 7 (by decide)
      (Fin.cases blocked_1_2_0 (Fin.cases blocked_1_2_1 (Fin.cases blocked_1_2_2 (Fin.cases blocked_1_2_3 (Fin.cases blocked_1_2_4 (Fin.cases blocked_1_2_5 (Fin.cases blocked_1_2_6 (fun i : Fin 0 => Fin.elim0 i))))))))
  have phase_1_3 : BlockedFromPrimes spec [(5, 3), (3, 1), (2, 0)] :=
    blockedFromPrimes_of_all_residues [(5, 3), (3, 1), (2, 0)] 7 (by decide)
      (Fin.cases blocked_1_3_0 (Fin.cases blocked_1_3_1 (Fin.cases blocked_1_3_2 (Fin.cases blocked_1_3_3 (Fin.cases blocked_1_3_4 (Fin.cases blocked_1_3_5 (Fin.cases blocked_1_3_6 (fun i : Fin 0 => Fin.elim0 i))))))))
  have phase_1_4 : BlockedFromPrimes spec [(5, 4), (3, 1), (2, 0)] :=
    blockedFromPrimes_of_all_residues [(5, 4), (3, 1), (2, 0)] 7 (by decide)
      (Fin.cases blocked_1_4_0 (Fin.cases blocked_1_4_1 (Fin.cases blocked_1_4_2 (Fin.cases blocked_1_4_3 (Fin.cases blocked_1_4_4 (Fin.cases blocked_1_4_5 (Fin.cases blocked_1_4_6 (fun i : Fin 0 => Fin.elim0 i))))))))
  have phase_1 : BlockedFromPrimes spec [(3, 1), (2, 0)] :=
    blockedFromPrimes_of_all_residues [(3, 1), (2, 0)] 5 (by decide)
      (Fin.cases phase_1_0 (Fin.cases phase_1_1 (Fin.cases phase_1_2 (Fin.cases phase_1_3 (Fin.cases phase_1_4 (fun i : Fin 0 => Fin.elim0 i))))))
  have phase_2_0 : BlockedFromPrimes spec [(5, 0), (3, 2), (2, 0)] :=
    blockedFromPrimes_of_all_residues [(5, 0), (3, 2), (2, 0)] 7 (by decide)
      (Fin.cases blocked_2_0_0 (Fin.cases blocked_2_0_1 (Fin.cases blocked_2_0_2 (Fin.cases blocked_2_0_3 (Fin.cases blocked_2_0_4 (Fin.cases blocked_2_0_5 (Fin.cases blocked_2_0_6 (fun i : Fin 0 => Fin.elim0 i))))))))
  have phase_2_1 : BlockedFromPrimes spec [(5, 1), (3, 2), (2, 0)] :=
    blockedFromPrimes_of_all_residues [(5, 1), (3, 2), (2, 0)] 7 (by decide)
      (Fin.cases blocked_2_1_0 (Fin.cases blocked_2_1_1 (Fin.cases blocked_2_1_2 (Fin.cases blocked_2_1_3 (Fin.cases blocked_2_1_4 (Fin.cases blocked_2_1_5 (Fin.cases blocked_2_1_6 (fun i : Fin 0 => Fin.elim0 i))))))))
  have phase_2_2 : BlockedFromPrimes spec [(5, 2), (3, 2), (2, 0)] :=
    blockedFromPrimes_of_all_residues [(5, 2), (3, 2), (2, 0)] 7 (by decide)
      (Fin.cases blocked_2_2_0 (Fin.cases blocked_2_2_1 (Fin.cases blocked_2_2_2 (Fin.cases blocked_2_2_3 (Fin.cases blocked_2_2_4 (Fin.cases blocked_2_2_5 (Fin.cases blocked_2_2_6 (fun i : Fin 0 => Fin.elim0 i))))))))
  have phase_2_3 : BlockedFromPrimes spec [(5, 3), (3, 2), (2, 0)] :=
    blockedFromPrimes_of_all_residues [(5, 3), (3, 2), (2, 0)] 7 (by decide)
      (Fin.cases blocked_2_3_0 (Fin.cases blocked_2_3_1 (Fin.cases blocked_2_3_2 (Fin.cases blocked_2_3_3 (Fin.cases blocked_2_3_4 (Fin.cases blocked_2_3_5 (Fin.cases blocked_2_3_6 (fun i : Fin 0 => Fin.elim0 i))))))))
  have phase_2_4 : BlockedFromPrimes spec [(5, 4), (3, 2), (2, 0)] :=
    blockedFromPrimes_of_all_residues [(5, 4), (3, 2), (2, 0)] 7 (by decide)
      (Fin.cases blocked_2_4_0 (Fin.cases blocked_2_4_1 (Fin.cases blocked_2_4_2 (Fin.cases blocked_2_4_3 (Fin.cases blocked_2_4_4 (Fin.cases blocked_2_4_5 (Fin.cases blocked_2_4_6 (fun i : Fin 0 => Fin.elim0 i))))))))
  have phase_2 : BlockedFromPrimes spec [(3, 2), (2, 0)] :=
    blockedFromPrimes_of_all_residues [(3, 2), (2, 0)] 5 (by decide)
      (Fin.cases phase_2_0 (Fin.cases phase_2_1 (Fin.cases phase_2_2 (Fin.cases phase_2_3 (Fin.cases phase_2_4 (fun i : Fin 0 => Fin.elim0 i))))))
  exact
    blockedFromPrimes_of_all_residues [(2, 0)] 3 (by decide)
      (Fin.cases phase_0 (Fin.cases phase_1 (Fin.cases phase_2 (fun i : Fin 0 => Fin.elim0 i))))

#print axioms even_of_sources

end Fleet687.Exact149
