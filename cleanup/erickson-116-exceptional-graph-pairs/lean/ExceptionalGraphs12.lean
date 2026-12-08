import HomogeneousAvoid

namespace EricksonExceptionalGraphs
open EricksonSevenFinite OMA.S_opg_exact_colorings_of_graphs

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem avoid_49466_1586 : ¬ P 49466 1586 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 49466 1586 :=
    checked (w := ⟨5,315,0,⟨2,0,2,0,0,0,0,0,0⟩⟩) (c := 49466)
      (mask := 2 ^ 1586) (by decide +kernel) 1586 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_53330_1586 : ¬ P 53330 1586 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 53330 1586 :=
    checked (w := ⟨8,327,0,⟨2,0,2,0,0,0,0,0,0⟩⟩) (c := 53330)
      (mask := 2 ^ 1586) (by decide +kernel) 1586 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_40857_1587 : ¬ P 40857 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 40857 1587 :=
    checked (w := ⟨28,285,2,⟨2,1,2,1,1,2,1,1,1⟩⟩) (c := 40857)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_54633_1587 : ¬ P 54633 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 54633 1587 :=
    checked (w := ⟨209,257,0,⟨2,0,2,0,0,0,0,0,0⟩⟩) (c := 54633)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_54675_1587 : ¬ P 54675 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 54675 1587 :=
    checked (w := ⟨11,331,1,⟨2,1,2,1,0,1,1,0,0⟩⟩) (c := 54675)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_57345_1587 : ¬ P 57345 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 57345 1587 :=
    checked (w := ⟨286,58,0,⟨2,1,0,0,0,0,2,0,0⟩⟩) (c := 57345)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_59406_1587 : ¬ P 59406 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 59406 1587 :=
    checked (w := ⟨29,344,0,⟨2,1,2,1,0,0,1,0,0⟩⟩) (c := 59406)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_67179_1587 : ¬ P 67179 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 67179 1587 :=
    checked (w := ⟨101,353,0,⟨2,0,2,0,0,0,0,0,0⟩⟩) (c := 67179)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

end EricksonExceptionalGraphs
