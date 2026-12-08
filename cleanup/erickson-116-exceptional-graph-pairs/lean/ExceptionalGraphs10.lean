import HomogeneousAvoid

namespace EricksonExceptionalGraphs
open EricksonSevenFinite OMA.S_opg_exact_colorings_of_graphs

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem avoid_45244_1585 : ¬ P 45244 1585 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 45244 1585 :=
    checked (w := ⟨14,301,0,⟨2,1,2,1,0,0,0,0,0⟩⟩) (c := 45244)
      (mask := 2 ^ 1585) (by decide +kernel) 1585 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_52070_1586 : ¬ P 52070 1586 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 52070 1586 :=
    checked (w := ⟨77,314,0,⟨2,1,2,1,0,0,0,0,0⟩⟩) (c := 52070)
      (mask := 2 ^ 1586) (by decide +kernel) 1586 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_45855_1587 : ¬ P 45855 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 45855 1587 :=
    checked (w := ⟨57,298,1,⟨2,1,2,1,0,1,1,1,0⟩⟩) (c := 45855)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_49539_1587 : ¬ P 49539 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 49539 1587 :=
    checked (w := ⟨13,315,1,⟨2,1,2,1,0,1,1,1,0⟩⟩) (c := 49539)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_58725_1587 : ¬ P 58725 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 58725 1587 :=
    checked (w := ⟨320,24,1,⟨2,1,1,1,0,1,2,0,0⟩⟩) (c := 58725)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_60732_1587 : ¬ P 60732 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 60732 1587 :=
    checked (w := ⟨5,349,0,⟨0,2,2,0,0,0,0,0,0⟩⟩) (c := 60732)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_61509_1587 : ¬ P 61509 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 61509 1587 :=
    checked (w := ⟨215,278,0,⟨2,0,2,0,0,0,0,0,0⟩⟩) (c := 61509)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_62166_1587 : ¬ P 62166 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 62166 1587 :=
    checked (w := ⟨9,353,0,⟨2,1,2,0,0,0,0,0,0⟩⟩) (c := 62166)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

end EricksonExceptionalGraphs
