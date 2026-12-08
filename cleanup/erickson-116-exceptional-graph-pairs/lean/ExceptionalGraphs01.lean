import HomogeneousAvoid

namespace EricksonExceptionalGraphs
open EricksonSevenFinite OMA.S_opg_exact_colorings_of_graphs

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem avoid_54627_1587 : ¬ P 54627 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 54627 1587 :=
    checked (w := ⟨5,331,0,⟨2,1,2,0,0,0,0,0,0⟩⟩) (c := 54627)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_58737_1587 : ¬ P 58737 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 58737 1587 :=
    checked (w := ⟨13,343,1,⟨2,1,2,1,0,1,1,1,0⟩⟩) (c := 58737)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_59370_1587 : ¬ P 59370 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 59370 1587 :=
    checked (w := ⟨8,345,0,⟨2,1,2,0,0,0,0,0,0⟩⟩) (c := 59370)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_62853_1587 : ¬ P 62853 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 62853 1587 :=
    checked (w := ⟨17,355,0,⟨0,2,2,0,0,0,0,0,0⟩⟩) (c := 62853)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_65016_1587 : ¬ P 65016 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 65016 1587 :=
    checked (w := ⟨35,361,0,⟨0,2,2,0,0,0,0,0,0⟩⟩) (c := 65016)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_65781_1587 : ¬ P 65781 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 65781 1587 :=
    checked (w := ⟨196,306,1,⟨2,1,2,1,0,1,1,1,0⟩⟩) (c := 65781)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

end EricksonExceptionalGraphs
