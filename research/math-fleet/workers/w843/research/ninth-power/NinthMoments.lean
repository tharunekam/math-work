import TenthMoments
import NinthArithmetic

/-! Upper truncation of rank four on the two additional large prime blocks. -/

namespace Fleet687.Bonferroni

open Finset

theorem large_block_quintic_loss (x r : ℕ) (large : 7 ≤ r) :
    let P := scaleBlock x r
    let v := fun p : ℕ => (p:ℝ)⁻¹
    1/3 ≤ blockTrunc P v 4 ∧
    (blockTrunc P v 4 - blockTrunc P v 5)/blockTrunc P v 4 ≤ ((49:ℝ)/50)^5/40 := by
  let P := scaleBlock x r
  let v := fun p : ℕ => (p:ℝ)⁻¹
  let S := ∑ p ∈ P, v p
  have data := scale_block_small_mass x r large
  have nonnegative (p : ℕ) : 0 ≤ v p := by dsimp [v]; positivity
  have sNonneg : 0 ≤ S := sum_nonneg fun p _ => nonnegative p
  have mass : S ≤ 49/50 := data.1
  have bounds (p : ℕ) (hp : p ∈ P) : 0 ≤ v p ∧ v p ≤ 1 := by
    obtain ⟨lo,hi⟩ := data.2 p hp
    exact ⟨lo, hi.trans (by norm_num)⟩
  have moments (k : ℕ) : (((2*k+1).factorial : ℕ) : ℝ) *
      (blockTrunc P v (2*k) - blockTrunc P v (2*k+1)) ≤ S^(2*k+1) := by
    rw [block_trunc_gap]
    exact factorial_rankMass P v nonnegative (2*k+1)
  have three := moments 1
  have five := moments 2
  norm_num [Nat.factorial] at three five
  have two := (large_block_cubic_loss x r large).1
  have lower := (block_trunc_envelopes P v bounds 1).1
  have upper := (block_trunc_envelopes P v bounds 2).2
  have inclusion : blockTrunc P v 3 ≤ blockTrunc P v 4 := lower.trans upper
  have cube := pow_le_pow_left₀ sNonneg mass 3
  have positive : 1/3 ≤ blockTrunc P v 4 := by
    apply ninth_quartic_lower
    linarith only [two, three, inclusion, cube]
  exact ⟨positive, ninth_quartic_loss sNonneg mass five positive⟩

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.large_block_quintic_loss
