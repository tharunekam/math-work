import FormalConjecturesForMathlib.Combinatorics.Basic

/-! Explicit integer Sidon witnesses for the two residual extension fields that
use the direct arc certificate, together with the initial prime case. -/

namespace W91.SmallQuarticRulers

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

private theorem le_h_of_witness (k n : ℕ) (A : Finset ℕ)
    (hsub : A ⊆ Finset.Icc 1 n) (hcard : A.card = k) (hSidon : IsSidon (A : Set ℕ)) :
    k ≤ (Finset.Icc 1 n).maxSidonSubsetCard := by
  rw [← hcard]
  unfold Finset.maxSidonSubsetCard
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hSidon⟩)

theorem five_le_h_twelve : 5 ≤ (Finset.Icc 1 12 : Finset ℕ).maxSidonSubsetCard := by
  exact le_h_of_witness 5 12 {1,3,8,11,12}
    (by decide) (by decide) (by decide)

theorem eight_le_h_forty_five : 8 ≤ (Finset.Icc 1 45 : Finset ℕ).maxSidonSubsetCard := by
  exact le_h_of_witness 8 45 {4,5,7,11,19,24,35,45}
    (by decide) (by decide) (by decide)

theorem nine_le_h_sixty : 9 ≤ (Finset.Icc 1 60 : Finset ℕ).maxSidonSubsetCard := by
  exact le_h_of_witness 9 60 {2,14,18,21,23,29,46,47,60}
    (by decide) (by decide) (by decide)

theorem seven_le_h_twenty_six : 7 ≤ (Finset.Icc 1 26 : Finset ℕ).maxSidonSubsetCard := by
  exact le_h_of_witness 7 26 {1,2,5,11,19,24,26}
    (by decide) (by decide) (by decide)

theorem h_five_eq_three : (Finset.Icc 1 5 : Finset ℕ).maxSidonSubsetCard = 3 := by
  decide

end W91.SmallQuarticRulers
