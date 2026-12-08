import HomogeneousAvoid

namespace EricksonExceptionalGraphs
open EricksonSevenFinite OMA.S_opg_exact_colorings_of_graphs

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem avoid_54631_1585 : ¬ P 54631 1585 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 54631 1585 :=
    checked (w := ⟨6,331,0,⟨2,0,2,0,0,0,0,0,0⟩⟩) (c := 54631)
      (mask := 2 ^ 1585) (by decide +kernel) 1585 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_43460_1586 : ¬ P 43460 1586 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 43460 1586 :=
    checked (w := ⟨14,295,0,⟨2,1,2,1,0,0,1,0,0⟩⟩) (c := 43460)
      (mask := 2 ^ 1586) (by decide +kernel) 1586 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_47066_1586 : ¬ P 47066 1586 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 47066 1586 :=
    checked (w := ⟨38,305,0,⟨2,1,2,1,0,0,0,0,0⟩⟩) (c := 47066)
      (mask := 2 ^ 1586) (by decide +kernel) 1586 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_55971_1587 : ¬ P 55971 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 55971 1587 :=
    checked (w := ⟨25,335,0,⟨0,2,2,0,0,0,0,0,0⟩⟩) (c := 55971)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_62925_1587 : ¬ P 62925 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 62925 1587 :=
    checked (w := ⟨238,264,1,⟨2,1,2,1,0,1,1,1,0⟩⟩) (c := 62925)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

end EricksonExceptionalGraphs
