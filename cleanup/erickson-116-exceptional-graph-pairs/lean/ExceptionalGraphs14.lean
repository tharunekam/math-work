import HomogeneousAvoid

namespace EricksonExceptionalGraphs
open EricksonSevenFinite OMA.S_opg_exact_colorings_of_graphs

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem avoid_52015_1585 : ¬ P 52015 1585 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 52015 1585 :=
    checked (w := ⟨5,323,0,⟨2,1,2,0,0,0,0,0,0⟩⟩) (c := 52015)
      (mask := 2 ^ 1585) (by decide +kernel) 1585 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_53329_1585 : ¬ P 53329 1585 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 53329 1585 :=
    checked (w := ⟨92,314,0,⟨2,1,2,0,0,0,0,0,0⟩⟩) (c := 53329)
      (mask := 2 ^ 1585) (by decide +kernel) 1585 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_43395_1587 : ¬ P 43395 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 43395 1587 :=
    checked (w := ⟨8,295,0,⟨2,1,2,0,0,0,0,0,0⟩⟩) (c := 43395)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_58677_1587 : ¬ P 58677 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 58677 1587 :=
    checked (w := ⟨23,343,0,⟨0,2,2,0,0,0,0,0,0⟩⟩) (c := 58677)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_61485_1587 : ¬ P 61485 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 61485 1587 :=
    checked (w := ⟨29,350,0,⟨2,1,2,1,0,0,1,0,0⟩⟩) (c := 61485)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_63612_1587 : ¬ P 63612 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 63612 1587 :=
    checked (w := ⟨61,352,1,⟨2,1,2,1,0,1,1,1,0⟩⟩) (c := 63612)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_64335_1587 : ¬ P 64335 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 64335 1587 :=
    checked (w := ⟨122,338,0,⟨2,0,2,0,0,0,0,0,0⟩⟩) (c := 64335)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_65070_1587 : ¬ P 65070 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 65070 1587 :=
    checked (w := ⟨338,24,1,⟨2,1,1,1,0,1,2,0,0⟩⟩) (c := 65070)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

end EricksonExceptionalGraphs
