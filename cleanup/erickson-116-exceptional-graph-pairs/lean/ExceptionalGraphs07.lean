import HomogeneousAvoid

namespace EricksonExceptionalGraphs
open EricksonSevenFinite OMA.S_opg_exact_colorings_of_graphs

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem avoid_54632_1586 : ¬ P 54632 1586 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 54632 1586 :=
    checked (w := ⟨6,331,0,⟨2,1,2,0,0,0,0,0,0⟩⟩) (c := 54632)
      (mask := 2 ^ 1586) (by decide +kernel) 1586 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_50757_1587 : ¬ P 50757 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 50757 1587 :=
    checked (w := ⟨35,319,0,⟨0,2,2,0,0,0,0,0,0⟩⟩) (c := 50757)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_56007_1587 : ¬ P 56007 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 56007 1587 :=
    checked (w := ⟨230,129,0,⟨2,1,0,0,0,0,2,0,0⟩⟩) (c := 56007)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_56658_1587 : ¬ P 56658 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 56658 1587 :=
    checked (w := ⟨59,332,0,⟨2,0,2,0,0,0,0,0,0⟩⟩) (c := 56658)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_60093_1587 : ¬ P 60093 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 60093 1587 :=
    checked (w := ⟨117,327,1,⟨2,1,2,1,0,1,1,1,0⟩⟩) (c := 60093)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_62184_1587 : ¬ P 62184 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 62184 1587 :=
    checked (w := ⟨11,353,0,⟨2,0,2,0,0,0,0,0,0⟩⟩) (c := 62184)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_65763_1587 : ¬ P 65763 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 65763 1587 :=
    checked (w := ⟨11,363,1,⟨2,1,2,1,0,1,1,0,0⟩⟩) (c := 65763)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

end EricksonExceptionalGraphs
