import H1C00OriginalFourth
import Mathlib.Algebra.BigOperators.Fin

namespace W113Vega13.OriginalFourthCone
open scoped BigOperators
open QuadraticCertificate CanonicalCaseTable FlatVega C00Subtree4 AffineClosure

noncomputable def seven₆ (x : Fin 13 → ℝ) : ℝ :=
  x 2 + x 3 + x 5 + x 7 + x 8 + x 10 + x 11

noncomputable def seven₇ (x : Fin 13 → ℝ) : ℝ :=
  x 2 + x 3 + x 5 + x 7 + x 8 + x 10 + x 12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage_two_value (x : Fin 13 → ℝ) :
    evalLinear stage2 x = 2 * seven₆ x - (∑ i, x i) := by
  simp [evalLinear, stage2, seven₆, Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage_three_value (x : Fin 13 → ℝ) :
    evalLinear stage3 x = (∑ i, x i) - 2 * seven₇ x := by
  simp [evalLinear, stage3, seven₇, Fin.sum_univ_succ] <;> ring

theorem valid_fourth_region (w : Vertex → ℝ) (hw : Admissible w)
    (hc : InStrongCell (OuterForms.bits 0) w)
    (h₆ : 1 / 2 ≤ w (.inl 2) + w (.inl 3) + w (.inr 0) + w (.inr 2) +
      w (.inr 3) + w (.inr 5) + w (.inr 6))
    (h₇ : w (.inl 2) + w (.inl 3) + w (.inr 0) + w (.inr 2) +
      w (.inr 3) + w (.inr 5) + w (.inr 7) ≤ 1 / 2) :
    Valid t0 (weights w) := by
  let x := weights w
  have mass : (∑ i, x i) = 1 := weights_mass w hw
  have ha : 1 / 2 ≤ seven₆ x := h₆
  have hb : seven₇ x ≤ 1 / 2 := h₇
  have hd : Valid domain0 x := CanonicalCaseTable.valid 0 true w hw hc
  have hd₁ : Valid domain1 x := by
    refine push_valid 38 domain0 ⟨stage1, false⟩ x hd ?_
    change 0 ≤ evalLinear stage1 x
    have ones : ∀ i : Fin 13, stage1 i = 1 := by decide +kernel
    simpa only [evalLinear, ones, Int.cast_one, one_mul, mass] using (zero_le_one : (0 : ℝ) ≤ 1)
  have hd₂ : Valid domain2 x := by
    refine push_valid 38 domain1 ⟨stage2, false⟩ x hd₁ ?_
    change 0 ≤ evalLinear stage2 x
    rw [stage_two_value, mass]
    linarith only [ha]
  refine push_valid 38 domain2 ⟨stage3, false⟩ x hd₂ ?_
  change 0 ≤ evalLinear stage3 x
  rw [stage_three_value, mass]
  linarith only [hb]

theorem sparse_of_fourth_region (w : Vertex → ℝ) (hw : Admissible w)
    (hc : InStrongCell (OuterForms.bits 0) w)
    (h₆ : 1 / 2 ≤ w (.inl 2) + w (.inl 3) + w (.inr 0) + w (.inr 2) +
      w (.inr 3) + w (.inr 5) + w (.inr 6))
    (h₇ : w (.inl 2) + w (.inl 3) + w (.inr 0) + w (.inr 2) +
      w (.inr 3) + w (.inr 5) + w (.inr 7) ≤ 1 / 2) : SparseHalf w := by
  exact sparse_half_of_flat w
    (solve0 (weights w) (fun i => hw.nonneg _) (weights_mass w hw)
      (valid_fourth_region w hw hc h₆ h₇))

end W113Vega13.OriginalFourthCone

#print axioms W113Vega13.OriginalFourthCone.sparse_of_fourth_region
