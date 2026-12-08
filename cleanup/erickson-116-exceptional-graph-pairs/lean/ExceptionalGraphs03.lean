import HomogeneousAvoid

namespace EricksonExceptionalGraphs
open EricksonSevenFinite OMA.S_opg_exact_colorings_of_graphs

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem avoid_45245_1586 : ¬ P 45245 1586 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 45245 1586 :=
    checked (w := ⟨14,301,0,⟨2,1,2,1,0,0,1,0,0⟩⟩) (c := 45245)
      (mask := 2 ^ 1586) (by decide +kernel) 1586 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_49508_1586 : ¬ P 49508 1586 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 49508 1586 :=
    checked (w := ⟨201,243,1,⟨2,1,2,1,0,1,0,1,0⟩⟩) (c := 49508)
      (mask := 2 ^ 1586) (by decide +kernel) 1586 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_51426_1587 : ¬ P 51426 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 51426 1587 :=
    checked (w := ⟨32,321,1,⟨1,2,2,0,0,0,0,2,0⟩⟩) (c := 51426)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_62865_1587 : ¬ P 62865 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 62865 1587 :=
    checked (w := ⟨8,355,0,⟨2,1,2,0,0,0,0,0,0⟩⟩) (c := 62865)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_64305_1587 : ¬ P 64305 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 64305 1587 :=
    checked (w := ⟨43,359,0,⟨0,2,2,0,0,0,0,0,0⟩⟩) (c := 64305)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_65769_1587 : ¬ P 65769 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 65769 1587 :=
    checked (w := ⟨339,25,0,⟨2,1,1,0,0,0,2,0,0⟩⟩) (c := 65769)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_67902_1587 : ¬ P 67902 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 67902 1587 :=
    checked (w := ⟨5,369,0,⟨0,2,2,0,0,0,0,0,0⟩⟩) (c := 67902)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

end EricksonExceptionalGraphs
