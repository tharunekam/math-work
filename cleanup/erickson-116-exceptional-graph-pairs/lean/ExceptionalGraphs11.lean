import HomogeneousAvoid

namespace EricksonExceptionalGraphs
open EricksonSevenFinite OMA.S_opg_exact_colorings_of_graphs

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem avoid_43459_1585 : ¬ P 43459 1585 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 43459 1585 :=
    checked (w := ⟨14,295,0,⟨2,1,2,1,0,0,0,0,0⟩⟩) (c := 43459)
      (mask := 2 ^ 1585) (by decide +kernel) 1585 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_52069_1585 : ¬ P 52069 1585 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 52069 1585 :=
    checked (w := ⟨77,314,0,⟨2,1,2,0,0,0,0,0,0⟩⟩) (c := 52069)
      (mask := 2 ^ 1585) (by decide +kernel) 1585 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_54625_1585 : ¬ P 54625 1585 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 54625 1585 :=
    checked (w := ⟨9,331,0,⟨0,2,2,0,0,0,0,0,0⟩⟩) (c := 54625)
      (mask := 2 ^ 1585) (by decide +kernel) 1585 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_45854_1586 : ¬ P 45854 1586 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 45854 1586 :=
    checked (w := ⟨57,298,1,⟨2,1,2,1,0,1,0,1,0⟩⟩) (c := 45854)
      (mask := 2 ^ 1586) (by decide +kernel) 1586 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_58038_1587 : ¬ P 58038 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 58038 1587 :=
    checked (w := ⟨47,338,0,⟨2,1,2,1,0,0,1,0,0⟩⟩) (c := 58038)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_60105_1587 : ¬ P 60105 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 60105 1587 :=
    checked (w := ⟨227,263,0,⟨2,0,2,0,0,0,0,0,0⟩⟩) (c := 60105)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_65715_1587 : ¬ P 65715 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 65715 1587 :=
    checked (w := ⟨5,363,0,⟨2,1,2,0,0,0,0,0,0⟩⟩) (c := 65715)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_67185_1587 : ¬ P 67185 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 67185 1587 :=
    checked (w := ⟨23,367,0,⟨0,2,2,0,0,0,0,0,0⟩⟩) (c := 67185)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

end EricksonExceptionalGraphs
