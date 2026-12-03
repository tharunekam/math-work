import GaugeDefs
import TensorGrowth

noncomputable section
namespace MO387302.Gauge

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

private def twice {n : ℕ} (B : M n) : Channels n := !![B,0;0,B]

private theorem norm_twice {n : ℕ} (B : M n) : ‖flatten (twice B)‖ ≤ ‖B‖ := by
  have he : flatten (twice B) =
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ B).submatrix (indexEquiv n).symm (indexEquiv n).symm := by
    ext i j
    obtain ⟨⟨s,i⟩,rfl⟩ := (indexEquiv n).surjective i
    obtain ⟨⟨t,j⟩,rfl⟩ := (indexEquiv n).surjective j
    simp only [flatten_entry, submatrix_apply, Equiv.symm_apply_apply, kroneckerMap_apply]
    fin_cases s <;> fin_cases t <;> simp [twice]
  rw [he, MO387302.norm_submatrix_equiv_eq]
  exact MO387302.norm_one_kronecker_le B

private def channelAdj {n : ℕ} (Z : Channels n) : Channels n := fun s t ↦ (Z t s).transpose

private theorem flatten_channelAdj {n : ℕ} (Z : Channels n) :
    (flatten Z).transpose = flatten (channelAdj Z) := by
  ext i j
  obtain ⟨⟨s,i⟩,rfl⟩ := (indexEquiv n).surjective i
  obtain ⟨⟨t,j⟩,rfl⟩ := (indexEquiv n).surjective j
  simp [channelAdj]

private theorem coupled_gram {n : ℕ} (A : M n) (hs : A.transpose = -A) :
    channelAdj (coupled A) * coupled A =
      (9/16 : ℝ) • (1 : Channels n) + (25/16 : ℝ) • twice (A.transpose*A) := by
  apply Matrix.ext
  intro s t
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases s <;> fin_cases t <;>
    simp [channelAdj, coupled, twice, hs,
      smul_smul] <;> module

theorem coupled_norm_lt_one {n : ℕ} [NeZero n] (A : M n) (hs : A.transpose = -A)
    (hn : ‖A‖ < 1/2) : ‖flatten (coupled A)‖ < 1 := by
  let Z := flatten (coupled A)
  have hgram : Z.transpose * Z =
      (9/16:ℝ) • (1 : M (n*2)) + (25/16:ℝ) • flatten (twice (A.transpose*A)) := by
    rw [show Z.transpose = flatten (channelAdj (coupled A)) from flatten_channelAdj _,
      show Z = flatten (coupled A) from rfl, ← map_mul, coupled_gram A hs]
    simp
  have hzz : ‖Z.transpose*Z‖ = ‖Z‖^2 := by
    simpa only [conjTranspose_eq_transpose_of_trivial, pow_two] using l2_opNorm_conjTranspose_mul_self Z
  have hAA : ‖A.transpose*A‖ = ‖A‖^2 := by
    simpa only [conjTranspose_eq_transpose_of_trivial, pow_two] using l2_opNorm_conjTranspose_mul_self A
  have hb := norm_twice (A.transpose*A)
  rw [hAA] at hb
  have hle : ‖Z‖^2 ≤ 9/16 + (25/16:ℝ)*‖A‖^2 := calc
    ‖Z‖^2 = ‖Z.transpose*Z‖ := hzz.symm
    _ ≤ ‖(9/16:ℝ)•(1 : M (n*2))‖ + ‖(25/16:ℝ)•flatten (twice (A.transpose*A))‖ := by
      rw [hgram]; exact norm_add_le _ _
    _ ≤ _ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 9/16),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 25/16), norm_one, mul_one]
      linarith
  have hsmall := (sq_lt_sq₀ (norm_nonneg A) (by norm_num : (0:ℝ) ≤ 1/2)).2 hn
  change ‖Z‖ < 1
  nlinarith [sq_nonneg (‖Z‖-1)]

end MO387302.Gauge
