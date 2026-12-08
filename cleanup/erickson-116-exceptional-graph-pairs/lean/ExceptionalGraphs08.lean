import HomogeneousAvoid

namespace EricksonExceptionalGraphs
open EricksonSevenFinite OMA.S_opg_exact_colorings_of_graphs

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem avoid_54663_1587 : ¬ P 54663 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 54663 1587 :=
    checked (w := ⟨10,331,0,⟨2,1,2,1,0,0,0,0,0⟩⟩) (c := 54663)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_55320_1587 : ¬ P 55320 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 55320 1587 :=
    checked (w := ⟨41,333,0,⟨0,2,2,0,0,0,0,0,0⟩⟩) (c := 55320)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_59346_1587 : ¬ P 59346 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 59346 1587 :=
    checked (w := ⟨5,345,0,⟨0,2,2,0,0,0,0,0,0⟩⟩) (c := 59346)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_62901_1587 : ¬ P 62901 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 62901 1587 :=
    checked (w := ⟨32,355,1,⟨1,2,2,0,0,0,0,2,0⟩⟩) (c := 62901)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_62907_1587 : ¬ P 62907 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 62907 1587 :=
    checked (w := ⟨12,355,1,⟨2,1,2,1,0,1,1,1,0⟩⟩) (c := 62907)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_64275_1587 : ¬ P 64275 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 64275 1587 :=
    checked (w := ⟨13,359,0,⟨0,2,2,0,0,0,0,0,0⟩⟩) (c := 64275)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_64323_1587 : ¬ P 64323 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 64323 1587 :=
    checked (w := ⟨262,115,0,⟨2,1,0,0,0,0,2,0,0⟩⟩) (c := 64323)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_65793_1587 : ¬ P 65793 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 65793 1587 :=
    checked (w := ⟨257,257,0,⟨2,0,2,0,0,0,0,0,0⟩⟩) (c := 65793)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

end EricksonExceptionalGraphs
