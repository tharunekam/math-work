import HomogeneousAvoid

namespace EricksonExceptionalGraphs
open EricksonSevenFinite OMA.S_opg_exact_colorings_of_graphs

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem avoid_47065_1585 : ¬ P 47065 1585 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 47065 1585 :=
    checked (w := ⟨38,305,0,⟨2,1,2,0,0,0,0,0,0⟩⟩) (c := 47065)
      (mask := 2 ^ 1585) (by decide +kernel) 1585 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_56013_1587 : ¬ P 56013 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 56013 1587 :=
    checked (w := ⟨33,335,1,⟨1,2,2,0,0,0,0,2,0⟩⟩) (c := 56013)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_58683_1587 : ¬ P 58683 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 58683 1587 :=
    checked (w := ⟨8,343,0,⟨2,1,2,0,0,0,0,0,0⟩⟩) (c := 58683)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_58713_1587 : ¬ P 58713 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 58713 1587 :=
    checked (w := ⟨98,329,0,⟨2,1,2,1,0,0,1,0,0⟩⟩) (c := 58713)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_60810_1587 : ¬ P 60810 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 60810 1587 :=
    checked (w := ⟨13,349,1,⟨2,1,2,1,0,1,1,1,0⟩⟩) (c := 60810)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_64269_1587 : ¬ P 64269 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 64269 1587 :=
    checked (w := ⟨4,359,0,⟨2,1,2,0,0,0,0,0,0⟩⟩) (c := 64269)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_65046_1587 : ¬ P 65046 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 65046 1587 :=
    checked (w := ⟨251,260,0,⟨2,0,2,0,0,0,0,0,0⟩⟩) (c := 65046)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_66450_1587 : ¬ P 66450 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 66450 1587 :=
    checked (w := ⟨19,365,0,⟨0,2,2,0,0,0,0,0,0⟩⟩) (c := 66450)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

end EricksonExceptionalGraphs
