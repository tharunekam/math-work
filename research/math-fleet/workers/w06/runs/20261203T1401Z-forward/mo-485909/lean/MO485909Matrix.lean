import MO485909Defs

open WithLp
open scoped Matrix.Norms.L2Operator ENNReal

namespace OMA.S_mo_485909

theorem block_entry_norm_le (j : ℕ) (A : Block j) (i k : Fin (2 ^ j)) :
    ‖A i k‖ ≤ ‖A‖ := by
  let v : EuclideanSpace ℂ (Fin (2 ^ j)) := toLp 2 (Pi.single k 1)
  let T := Matrix.toEuclideanCLM (n := Fin (2 ^ j)) (𝕜 := ℂ) A
  have hcol : T v = toLp 2 (A.col k) := by
    simp only [T, v, Matrix.toEuclideanCLM_toLp, Matrix.mulVec_single_one]
  calc
    ‖A i k‖ = ‖T v i‖ := by rw [hcol] <;> rfl
    _ ≤ ‖T v‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖T‖ * ‖v‖ := T.le_opNorm v
    _ = ‖A‖ := by simp [T, v, Matrix.l2_opNorm_toEuclideanCLM]

theorem block_diag_isStarProjection (j : ℕ) (k : Fin (2 ^ j)) :
    IsStarProjection (Matrix.single k k (1 : ℂ) : Block j) := by
  rw [isStarProjection_iff']
  simp [Matrix.star_eq_conjTranspose]

theorem block_compl_norm_le_one (j : ℕ) (k : Fin (2 ^ j)) :
    ‖(1 : Block j) - Matrix.single k k (1 : ℂ)‖ ≤ 1 :=
  IsStarProjection.norm_le _ (block_diag_isStarProjection j k).one_sub

theorem block_compl_mul_single (j : ℕ) (i k : Fin (2 ^ j)) :
    ((1 : Block j) - Matrix.single i i (1 : ℂ)) * Matrix.single i k 1 = 0 := by
  simp [sub_mul]

theorem block_single_norm_one (j : ℕ) (i k : Fin (2 ^ j)) :
    ‖(Matrix.single i k (1 : ℂ) : Block j)‖ = 1 := by
  let A : Block j := Matrix.single i k 1
  have hsq := CStarRing.norm_star_mul_self (x := A)
  have hprod : star A * A = Matrix.single k k (1 : ℂ) := by
    simp [A, Matrix.star_eq_conjTranspose]
  have hdiag : ‖star A * A‖ = 1 := by
    rw [hprod, ← Matrix.diagonal_single, Matrix.l2_opNorm_diagonal, Pi.norm_single, norm_one]
  change ‖A‖ = 1
  nlinarith [norm_nonneg A]

@[simp] theorem row_block (j : ℕ) (k : Fin (2 ^ j)) :
    row j k j = Matrix.single 0 k (1 : ℂ) :=
  lp.single_apply_self _ _ _

theorem row_block_ne (j : ℕ) (k : Fin (2 ^ j)) {l : ℕ} (h : l ≠ j) :
    row j k l = 0 :=
  lp.single_apply_ne _ _ _ h

theorem norm_row (j : ℕ) (k : Fin (2 ^ j)) : ‖row j k‖ = 1 := by
  rw [row, lp.norm_single (by simp), block_single_norm_one]

theorem energy_row (j : ℕ) (k : Fin (2 ^ j)) :
    energy (row j k) = (2 ^ j : ℝ≥0∞)⁻¹ := by
  rw [energy, trace, tsum_eq_single j]
  · change (2 ^ j : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal (Matrix.trace (star (row j k j) * row j k j)).re = _
    simp [Matrix.star_eq_conjTranspose]
  · intro l hl
    change (2 ^ l : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal (Matrix.trace (star (row j k l) * row j k l)).re = _
    simp [row_block_ne j k hl]

theorem row_mul_entry (j : ℕ) (k b : Fin (2 ^ j)) (e : Algebra) :
    (row j k * e) j 0 b = e j k b := by
  change (row j k j * e j) 0 b = _
  simp

theorem diag_re_le_row_norm (j : ℕ) (k : Fin (2 ^ j)) (e : Algebra) :
    ((e j) k k).re ≤ ‖row j k * e‖ := by
  calc
    ((e j) k k).re ≤ ‖e j k k‖ := Complex.re_le_norm _
    _ = ‖(row j k * e) j 0 k‖ := by rw [row_mul_entry]
    _ ≤ ‖(row j k * e) j‖ := block_entry_norm_le j _ 0 k
    _ ≤ ‖row j k * e‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero _ _

end OMA.S_mo_485909
