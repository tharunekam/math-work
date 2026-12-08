import HomogeneousAvoid

namespace EricksonExceptionalGraphs
open EricksonSevenFinite OMA.S_opg_exact_colorings_of_graphs

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem avoid_49465_1585 : ¬ P 49465 1585 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 49465 1585 :=
    checked (w := ⟨9,315,0,⟨0,2,2,0,0,0,0,0,0⟩⟩) (c := 49465)
      (mask := 2 ^ 1585) (by decide +kernel) 1585 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_57387_1587 : ¬ P 57387 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 57387 1587 :=
    checked (w := ⟨149,305,0,⟨2,0,2,0,0,0,0,0,0⟩⟩) (c := 57387)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_58050_1587 : ¬ P 58050 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 58050 1587 :=
    checked (w := ⟨39,341,1,⟨1,2,2,0,0,0,0,2,0⟩⟩) (c := 58050)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_59424_1587 : ¬ P 59424 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 59424 1587 :=
    checked (w := ⟨292,58,0,⟨2,1,0,0,0,0,2,0,0⟩⟩) (c := 59424)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_62208_1587 : ¬ P 62208 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 62208 1587 :=
    checked (w := ⟨330,24,0,⟨2,1,1,0,0,0,2,0,0⟩⟩) (c := 62208)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_62931_1587 : ¬ P 62931 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 62931 1587 :=
    checked (w := ⟨14,355,1,⟨2,1,2,1,0,1,1,0,0⟩⟩) (c := 62931)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_63624_1587 : ¬ P 63624 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 63624 1587 :=
    checked (w := ⟨116,338,0,⟨2,0,2,0,0,0,0,0,0⟩⟩) (c := 63624)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_64986_1587 : ¬ P 64986 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 64986 1587 :=
    checked (w := ⟨5,361,0,⟨0,2,2,0,0,0,0,0,0⟩⟩) (c := 64986)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

end EricksonExceptionalGraphs
