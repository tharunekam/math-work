import HomogeneousAvoid

namespace EricksonExceptionalGraphs
open EricksonSevenFinite OMA.S_opg_exact_colorings_of_graphs

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem avoid_45853_1585 : ¬ P 45853 1585 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 45853 1585 :=
    checked (w := ⟨57,298,0,⟨2,1,2,1,0,0,1,0,0⟩⟩) (c := 45853)
      (mask := 2 ^ 1585) (by decide +kernel) 1585 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_50755_1585 : ¬ P 50755 1585 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 50755 1585 :=
    checked (w := ⟨33,319,0,⟨0,2,2,0,0,0,0,0,0⟩⟩) (c := 50755)
      (mask := 2 ^ 1585) (by decide +kernel) 1585 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_39867_1587 : ¬ P 39867 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 39867 1587 :=
    checked (w := ⟨170,150,0,⟨2,1,0,0,0,0,2,0,0⟩⟩) (c := 39867)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_58659_1587 : ¬ P 58659 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 58659 1587 :=
    checked (w := ⟨5,343,0,⟨0,2,2,0,0,0,0,0,0⟩⟩) (c := 58659)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_60750_1587 : ¬ P 60750 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 60750 1587 :=
    checked (w := ⟨23,349,0,⟨0,2,2,0,0,0,0,0,0⟩⟩) (c := 60750)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_61473_1587 : ¬ P 61473 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 61473 1587 :=
    checked (w := ⟨10,351,0,⟨2,1,2,1,0,0,0,0,0⟩⟩) (c := 61473)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_61491_1587 : ¬ P 61491 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 61491 1587 :=
    checked (w := ⟨131,326,0,⟨2,0,2,0,0,0,0,0,0⟩⟩) (c := 61491)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_65721_1587 : ¬ P 65721 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 65721 1587 :=
    checked (w := ⟨125,341,0,⟨2,0,2,0,0,0,0,0,0⟩⟩) (c := 65721)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

end EricksonExceptionalGraphs
