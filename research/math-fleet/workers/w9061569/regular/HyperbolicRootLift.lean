import Mathlib

namespace Erdos552

open Matrix

/-- An unconstrained root of a doubled operator, over the binary field. -/
theorem binary_doubled_operator_root {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι (ZMod 2)) :
    (fromBlocks (0 : Matrix ι ι (ZMod 2)) C 1 0) *
      (fromBlocks (0 : Matrix ι ι (ZMod 2)) C 1 0) =
        fromBlocks C 0 0 C := by
  simp [Matrix.fromBlocks_multiply]

/-- The paired hyperbolic lift preserves the matrix square. -/
theorem binary_hyperbolic_pair_square {ι : Type*} [Fintype ι]
    (R : Matrix ι ι (ZMod 2)) :
    (fromBlocks R 0 0 R.transpose) * (fromBlocks R 0 0 R.transpose) =
      fromBlocks (R * R) 0 0 (R * R).transpose := by
  simp [Matrix.fromBlocks_multiply, Matrix.transpose_mul]

/-- The matrix of the lifted bilinear form is alternating. -/
theorem binary_hyperbolic_pair_form {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι (ZMod 2)) :
    let J := fromBlocks (0 : Matrix ι ι (ZMod 2)) 1 1 0
    let T := fromBlocks R 0 0 R.transpose
    (J * T).transpose = J * T ∧ ∀ i, (J * T) i i = 0 := by
  dsimp
  constructor
  · simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose]
  · intro i
    rw [Matrix.fromBlocks_multiply]
    cases i <;> simp [Matrix.fromBlocks]

/-- An ordinary root of one isotropic block lifts to an alternating
    self-adjoint root on the paired hyperbolic space. -/
theorem binary_hyperbolic_root_lift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C R : Matrix ι ι (ZMod 2)) (h : R * R = C) :
    let J := fromBlocks (0 : Matrix ι ι (ZMod 2)) 1 1 0
    ∃ T : Matrix (ι ⊕ ι) (ι ⊕ ι) (ZMod 2),
      T * T = fromBlocks C 0 0 C.transpose ∧
      (J * T).transpose = J * T ∧ ∀ i, (J * T) i i = 0 := by
  refine ⟨fromBlocks R 0 0 R.transpose, ?_, ?_⟩
  · simpa only [h] using binary_hyperbolic_pair_square R
  · exact binary_hyperbolic_pair_form R

end Erdos552

#print axioms Erdos552.binary_doubled_operator_root
#print axioms Erdos552.binary_hyperbolic_pair_square
#print axioms Erdos552.binary_hyperbolic_pair_form
#print axioms Erdos552.binary_hyperbolic_root_lift
