import HomogeneousAvoid

namespace EricksonExceptionalGraphs
open EricksonSevenFinite OMA.S_opg_exact_colorings_of_graphs

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem avoid_49538_1586 : ¬ P 49538 1586 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 49538 1586 :=
    checked (w := ⟨13,315,1,⟨2,1,2,1,0,1,1,0,0⟩⟩) (c := 49538)
      (mask := 2 ^ 1586) (by decide +kernel) 1586 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_45861_1587 : ¬ P 45861 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 45861 1587 :=
    checked (w := ⟨15,303,0,⟨2,1,2,1,0,0,0,0,0⟩⟩) (c := 45861)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_47640_1587 : ¬ P 47640 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 47640 1587 :=
    checked (w := ⟨208,229,1,⟨2,1,2,1,0,1,1,1,0⟩⟩) (c := 47640)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_54705_1587 : ¬ P 54705 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 54705 1587 :=
    checked (w := ⟨74,323,0,⟨2,0,2,0,0,0,0,0,0⟩⟩) (c := 54705)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_60756_1587 : ¬ P 60756 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 60756 1587 :=
    checked (w := ⟨8,349,0,⟨2,1,2,0,0,0,0,0,0⟩⟩) (c := 60756)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_62841_1587 : ¬ P 62841 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 62841 1587 :=
    checked (w := ⟨5,355,0,⟨0,2,2,0,0,0,0,0,0⟩⟩) (c := 62841)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_63588_1587 : ¬ P 63588 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 63588 1587 :=
    checked (w := ⟨41,357,0,⟨0,2,2,0,0,0,0,0,0⟩⟩) (c := 63588)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

end EricksonExceptionalGraphs
