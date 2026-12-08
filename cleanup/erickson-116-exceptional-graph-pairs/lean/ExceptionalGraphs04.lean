import HomogeneousAvoid

namespace EricksonExceptionalGraphs
open EricksonSevenFinite OMA.S_opg_exact_colorings_of_graphs

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem avoid_54626_1586 : ¬ P 54626 1586 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 54626 1586 :=
    checked (w := ⟨5,331,0,⟨2,0,2,0,0,0,0,0,0⟩⟩) (c := 54626)
      (mask := 2 ^ 1586) (by decide +kernel) 1586 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_43461_1587 : ¬ P 43461 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 43461 1587 :=
    checked (w := ⟨14,295,1,⟨2,1,2,1,0,1,1,0,0⟩⟩) (c := 43461)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_49509_1587 : ¬ P 49509 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 49509 1587 :=
    checked (w := ⟨201,243,1,⟨2,1,2,1,0,1,1,1,0⟩⟩) (c := 49509)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_52017_1587 : ¬ P 52017 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 52017 1587 :=
    checked (w := ⟨13,323,0,⟨0,2,2,0,0,0,0,0,0⟩⟩) (c := 52017)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_56664_1587 : ¬ P 56664 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 56664 1587 :=
    checked (w := ⟨10,337,0,⟨2,1,2,1,0,0,0,0,0⟩⟩) (c := 56664)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_58665_1587 : ¬ P 58665 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 58665 1587 :=
    checked (w := ⟨59,338,0,⟨2,0,2,0,0,0,0,0,0⟩⟩) (c := 58665)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_60081_1587 : ¬ P 60081 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 60081 1587 :=
    checked (w := ⟨47,344,0,⟨2,1,2,1,0,0,1,0,0⟩⟩) (c := 60081)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

end EricksonExceptionalGraphs
