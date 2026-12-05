import H1C00OriginalNegative
import Mathlib.Algebra.BigOperators.Fin

namespace W113Vega13.OriginalSevenVertexHalf
open scoped BigOperators
open QuadraticCertificate CanonicalCaseTable FlatVega C00Subtree2 AffineClosure

def seven (x : Fin 13 → ℝ) : ℝ :=
  x 2 + x 3 + x 5 + x 7 + x 8 + x 10 + x 11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem second_stage_value (x : Fin 13 → ℝ) :
    evalLinear stage2 x = (∑ i, x i) - 2 * seven x := by
  simp [evalLinear, stage2, seven, Fin.sum_univ_succ] <;> ring

theorem seven_weights (w : Vertex → ℝ) :
    seven (weights w) =
      w (.inl 2) + w (.inl 3) + w (.inr 0) + w (.inr 2) +
        w (.inr 3) + w (.inr 5) + w (.inr 6) := by rfl

/-- The closed side of the original first C00 split, including equality. -/
theorem valid_seven_region (w : Vertex → ℝ) (hw : Admissible w)
    (hc : InStrongCell (OuterForms.bits 0) w)
    (h : w (.inl 2) + w (.inl 3) + w (.inr 0) + w (.inr 2) +
      w (.inr 3) + w (.inr 5) + w (.inr 6) ≤ 1 / 2) : Valid t0 (weights w) := by
  let x := weights w
  have mass : (∑ i, x i) = 1 := weights_mass w hw
  have hseven : seven x ≤ 1 / 2 := by
    simpa only [x, seven_weights] using h
  have hd : Valid domain0 x := CanonicalCaseTable.valid 0 true w hw hc
  have hd₁ : Valid domain1 x := by
    refine push_valid 38 domain0 ⟨stage1, false⟩ x hd ?_
    change 0 ≤ evalLinear stage1 x
    have ones : ∀ i : Fin 13, stage1 i = 1 := by decide +kernel
    simpa only [evalLinear, ones, Int.cast_one, one_mul, mass] using (zero_le_one : (0 : ℝ) ≤ 1)
  have hd₂ : Valid domain2 x := by
    refine push_valid 38 domain1 ⟨stage2, false⟩ x hd₁ ?_
    change 0 ≤ evalLinear stage2 x
    rw [second_stage_value, mass]
    linarith only [hseven]
  exact hd₂

theorem sparse_of_seven_le (w : Vertex → ℝ) (hw : Admissible w)
    (hc : InStrongCell (OuterForms.bits 0) w)
    (h : w (.inl 2) + w (.inl 3) + w (.inr 0) + w (.inr 2) +
      w (.inr 3) + w (.inr 5) + w (.inr 6) ≤ 1 / 2) : SparseHalf w := by
  exact sparse_half_of_flat w
    (solve0 (weights w) (fun i => hw.nonneg _) (weights_mass w hw)
      (valid_seven_region w hw hc h))

end W113Vega13.OriginalSevenVertexHalf

#print axioms W113Vega13.OriginalSevenVertexHalf.sparse_of_seven_le
