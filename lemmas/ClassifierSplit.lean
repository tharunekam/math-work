import ClassifierComponentObstruction

/-! The 14+21 incidence obstruction, directly from the two cross blocks of
the squared point- and line-collinearity matrices. Session sess-20261210-0059-a615. -/
namespace Cage70.ComponentObstruction
open Matrix

abbrev R := Matrix (Fin 14) (Fin 21) (ZMod 5)
abbrev N := Matrix (Fin 14 ⊕ Fin 21) (Fin 14 ⊕ Fin 21) (ZMod 5)
def ones : M := of fun _ _ => 1
def rect : R := of fun _ _ => 1
def inc (F H : R) : N := fromBlocks 0 F Hᵀ 1
def col (B : N) : N := B * Bᵀ - 3 • (1 : N)
def score (F H : R) : M := Fᵀ * F + Hᵀ * H - 4 • (1 : M)

structure Regular (F : R) : Prop where
  binary : ∀ i j, F i j = 0 ∨ F i j = 1
  rows : ∀ i, ∑ j, F i j = 3
  cols : ∀ j, ∑ i, F i j = 2

lemma gram_diag {F : R} (h : Regular F) (j : Fin 21) : (Fᵀ * F) j j = 2 := by
  rw [Matrix.mul_apply, ← h.cols j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases h.binary i j with hij | hij <;> simp [hij]

lemma gram_rect {F : R} (h : Regular F) : Fᵀ * rect = 2 • ones := by
  ext i j
  simp [rect, ones, Matrix.mul_apply, h.cols, nsmul_eq_mul]

lemma gram_row {F : R} (h : Regular F) : (Fᵀ * F) * ones = 6 • ones := by
  have hf : F * ones = 3 • rect := by
    ext i j
    simp [ones, rect, Matrix.mul_apply, h.rows, nsmul_eq_mul]
  rw [Matrix.mul_assoc, hf, Matrix.mul_smul, gram_rect h, smul_smul]
  rfl

lemma inc_transpose (F H : R) : (inc F H)ᵀ = inc H F := by
  simp [inc, Matrix.fromBlocks_transpose]

lemma col_blocks (F H : R) : col (inc F H) =
    fromBlocks (F * Fᵀ - 3 • (1 : Matrix (Fin 14) (Fin 14) (ZMod 5))) F Fᵀ
      (Hᵀ * H - 2 • (1 : M)) := by
  rw [col, inc_transpose, inc, inc, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, Matrix.mul_one, Matrix.one_mul]
  ext (i | i) (j | j) <;>
    simp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply] <;>
    simp [nsmul_eq_mul]
  split <;> ring

lemma cross_block (F H : R) (hc : ∀ i j,
    (col (inc F H) ^ 2) (Sum.inl i) (Sum.inr j) = 1) :
    F * (score F H - 1) = rect := by
  have h' : (F * Fᵀ - 3 • (1 : Matrix (Fin 14) (Fin 14) (ZMod 5))) * F +
      F * (Hᵀ * H - 2 • (1 : M)) = rect := by
    ext i j
    specialize hc i j
    rw [pow_two, col_blocks, Matrix.fromBlocks_multiply] at hc
    exact hc
  rw [← h', score]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_assoc,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  abel

theorem split_impossible {F H : R} (hf : Regular F) (hh : Regular H)
    (points : ∀ i j, (col (inc F H) ^ 2) (Sum.inl i) (Sum.inr j) = 1)
    (lines : ∀ i j, (col (inc F H)ᵀ ^ 2) (Sum.inl i) (Sum.inr j) = 1) : False := by
  have left : score F H * ones = 8 • ones := by
    rw [score, sub_mul, add_mul, gram_row hf, gram_row hh, smul_mul_assoc, one_mul]
    abel
  have sym : (score F H)ᵀ = score F H := by simp [score]
  have right := congrArg Matrix.transpose left
  have tr : (score F H).trace = 0 := by
    have d : ∀ i, (score F H) i i = 0 := by
      intro i
      simp only [score, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        gram_diag hf, gram_diag hh, Matrix.one_apply_eq]
      decide
    simp [Matrix.trace, Matrix.diag_apply, d]
  have trans : onesᵀ = ones := rfl
  simp only [Matrix.transpose_mul, Matrix.transpose_smul, sym, trans] at right
  apply trace_obstruction (score F H) ones tr _ left right
  · ext i j
    simp [ones, Matrix.mul_apply, nsmul_eq_mul]
  · rw [inc_transpose] at lines
    have h1 := cross_block F H points
    have h2 := cross_block H F lines
    rw [show score H F = score F H by unfold score; rw [add_comm]] at h2
    have add4 : score F H + 4 = Fᵀ * F + Hᵀ * H := by
      rw [score, show (4 : M) = 4 • (1 : M) by norm_num [nsmul_eq_mul], sub_add_cancel]
    rw [add4, add_mul, Matrix.mul_assoc, Matrix.mul_assoc, h1, h2, gram_rect hf, gram_rect hh]
    abel
  · simp [Matrix.trace, Matrix.diag_apply, ones]

end Cage70.ComponentObstruction
#print axioms Cage70.ComponentObstruction.split_impossible
