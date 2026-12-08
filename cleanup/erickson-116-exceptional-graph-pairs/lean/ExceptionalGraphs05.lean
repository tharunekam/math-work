import HomogeneousAvoid

namespace EricksonExceptionalGraphs
open EricksonSevenFinite OMA.S_opg_exact_colorings_of_graphs

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem avoid_47639_1586 : ¬ P 47639 1586 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 47639 1586 :=
    checked (w := ⟨208,229,1,⟨2,1,2,1,0,1,0,1,0⟩⟩) (c := 47639)
      (mask := 2 ^ 1586) (by decide +kernel) 1586 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_45246_1587 : ¬ P 45246 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 45246 1587 :=
    checked (w := ⟨14,301,1,⟨2,1,2,1,0,1,1,0,0⟩⟩) (c := 45246)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_56706_1587 : ¬ P 56706 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 56706 1587 :=
    checked (w := ⟨256,94,0,⟨2,1,0,0,0,0,2,0,0⟩⟩) (c := 56706)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_59382_1587 : ¬ P 59382 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 59382 1587 :=
    checked (w := ⟨41,345,0,⟨0,2,2,0,0,0,0,0,0⟩⟩) (c := 59382)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_60045_1587 : ¬ P 60045 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 60045 1587 :=
    checked (w := ⟨13,347,0,⟨0,2,2,0,0,0,0,0,0⟩⟩) (c := 60045)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_65733_1587 : ¬ P 65733 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 65733 1587 :=
    checked (w := ⟨8,363,0,⟨2,1,2,0,0,0,0,0,0⟩⟩) (c := 65733)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_67173_1587 : ¬ P 67173 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 67173 1587 :=
    checked (w := ⟨5,367,0,⟨2,1,2,0,0,0,0,0,0⟩⟩) (c := 67173)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

end EricksonExceptionalGraphs
