import Gauge

noncomputable section
namespace MO387302.Gauge
open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

private def includeColor (n : ℕ) (s : Fin 2) : Matrix (Fin (n*2)) (Fin n) ℝ :=
  fun a i => if a = indexEquiv n (s,i) then 1 else 0

private theorem include_left {m : ℕ} (s : Fin 2) (A : Matrix (Fin (n*2)) (Fin m) ℝ)
    (i : Fin n) (j : Fin m) :
    ((includeColor n s).transpose * A) i j = A (indexEquiv n (s,i)) j := by
  simp [Matrix.mul_apply, includeColor, Matrix.transpose_apply, ite_mul]

private theorem include_right {m : ℕ} (s : Fin 2) (A : Matrix (Fin m) (Fin (n*2)) ℝ)
    (i : Fin m) (j : Fin n) :
    (A * includeColor n s) i j = A i (indexEquiv n (s,j)) := by
  simp [Matrix.mul_apply, includeColor, mul_ite]

private theorem include_gram (s : Fin 2) :
    (includeColor n s).transpose * includeColor n s = 1 := by
  ext i j
  rw [include_left]
  simp [includeColor, Matrix.one_apply]

private theorem include_norm [NeZero n] (s : Fin 2) : ‖includeColor n s‖ = 1 := by
  have e := Matrix.l2_opNorm_conjTranspose_mul_self (includeColor n s)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, include_gram, norm_one] at e
  nlinarith [norm_nonneg (includeColor n s)]

private theorem compress (Z : Channels n) (s t : Fin 2) :
    (includeColor n s).transpose * flatten Z * includeColor n t = Z s t := by
  ext i j
  rw [include_right, include_left, flatten_entry]

private theorem norm_compress [NeZero n] (Z : Channels n) (s t : Fin 2) :
    ‖Z s t‖ ≤ ‖flatten Z‖ := by
  rw [← compress Z s t]
  calc
    _ ≤ ‖(includeColor n s).transpose * flatten Z‖ * ‖includeColor n t‖ :=
      Matrix.l2_opNorm_mul _ _
    _ ≤ (‖(includeColor n s).transpose‖ * ‖flatten Z‖) * ‖includeColor n t‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = _ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose,
        include_norm, include_norm, one_mul, mul_one]

private theorem flatten_rot_transpose :
    (flatten (rot n)).transpose = flatten (rotT n) := by
  ext a b
  obtain ⟨⟨s,i⟩,rfl⟩ := (indexEquiv n).surjective a
  obtain ⟨⟨t,j⟩,rfl⟩ := (indexEquiv n).surjective b
  simp only [Matrix.transpose_apply, flatten_entry]
  fin_cases s <;> fin_cases t <;>
    norm_num [rot, rotT, Matrix.one_apply, Matrix.ofNat_apply, eq_comm]

private theorem inverse_mix (Z : Channels n) :
    (1/10 : ℝ) • (rotT n * mixL Z * rot n) = Z := by
  have f := rotT_rot n
  calc
    _ = (1/10 * (1/10) : ℝ) • ((rotT n * rot n) * Z * (rotT n * rot n)) := by
      simp only [mixL, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    _ = Z := by
      rw [f]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
      norm_num

/-- Compression between the two orthogonal colour channels in the physical interleaving. -/
theorem compression_norm_le [NeZero n] (Z : Channels n) : ‖Z 1 0‖ ≤ ‖flatten (mixL Z)‖ := by
  have gram : flatten (rotT n) * flatten (rot n) = (10 : ℝ) • (1 : M (n*2)) := by
    simpa only [map_smul, map_mul, map_one] using congrArg flatten (rotT_rot n)
  have E := Matrix.l2_opNorm_conjTranspose_mul_self (flatten (rot n))
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, flatten_rot_transpose, gram, norm_smul, norm_one,
    mul_one] at E
  norm_num at E
  have te : ‖flatten (rotT n)‖ = ‖flatten (rot n)‖ := by
    rw [← flatten_rot_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.l2_opNorm_conjTranspose]
  have back : flatten Z = (1/10 : ℝ) • (flatten (rotT n) * flatten (mixL Z) * flatten (rot n)) := by
    simpa only [map_smul, map_mul] using congrArg flatten (inverse_mix Z).symm
  apply (norm_compress Z 1 0).trans
  calc
    ‖flatten Z‖ = (1/10 : ℝ) * ‖flatten (rotT n) * flatten (mixL Z) * flatten (rot n)‖ := by
      rw [back, norm_smul]; norm_num
    _ ≤ (1/10 : ℝ) * ((‖flatten (rotT n)‖ * ‖flatten (mixL Z)‖) * ‖flatten (rot n)‖) := by
      gcongr
      exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
        (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ = ‖flatten (mixL Z)‖ := by
      rw [te]
      linear_combination -(1/10 : ℝ) * ‖flatten (mixL Z)‖ * E

end MO387302.Gauge
