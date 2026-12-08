import HomogeneousAvoid

namespace EricksonExceptionalGraphs
open EricksonSevenFinite OMA.S_opg_exact_colorings_of_graphs

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem avoid_48278_1586 : ¬ P 48278 1586 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 48278 1586 :=
    checked (w := ⟨28,310,1,⟨2,1,2,1,0,1,1,0,0⟩⟩) (c := 48278)
      (mask := 2 ^ 1586) (by decide +kernel) 1586 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_50756_1586 : ¬ P 50756 1586 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 50756 1586 :=
    checked (w := ⟨34,319,0,⟨0,2,2,0,0,0,0,0,0⟩⟩) (c := 50756)
      (mask := 2 ^ 1586) (by decide +kernel) 1586 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_52016_1586 : ¬ P 52016 1586 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 52016 1586 :=
    checked (w := ⟨12,323,0,⟨0,2,2,0,0,0,0,0,0⟩⟩) (c := 52016)
      (mask := 2 ^ 1586) (by decide +kernel) 1586 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_53318_1586 : ¬ P 53318 1586 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 53318 1586 :=
    checked (w := ⟨6,327,0,⟨2,1,2,0,0,0,0,0,0⟩⟩) (c := 53318)
      (mask := 2 ^ 1586) (by decide +kernel) 1586 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_56043_1587 : ¬ P 56043 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 56043 1587 :=
    checked (w := ⟨207,264,1,⟨2,1,2,1,0,1,1,1,0⟩⟩) (c := 56043)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

theorem avoid_61449_1587 : ¬ P 61449 1587 := by
  obtain ⟨w, hw⟩ : ∃ w : Template, Fits w 61449 1587 :=
    checked (w := ⟨23,351,0,⟨0,2,2,0,0,0,0,0,0⟩⟩) (c := 61449)
      (mask := 2 ^ 1587) (by decide +kernel) 1587 (by decide +kernel)
  exact homogeneous_avoids hw

end EricksonExceptionalGraphs
