import Mathlib

namespace Erdos552

/-- The image of a square-zero self-adjoint operator is totally isotropic. -/
theorem primitive_image_isotropic {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (G T : Matrix ι ι K) (hself : T.transpose * G = G * T)
    (hzero : T * T = 0) : T.transpose * G * T = 0 := by
  rw [hself, mul_assoc, hzero, mul_zero]

/-- For a square root, the induced primitive bilinear form is self-adjoint. -/
theorem primitive_power_self_adjoint {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι K) (hA : A.transpose = A) (hB : B = A * A) :
    A.transpose * B ^ 4 = B ^ 4 * A := by
  rw [hA, hB]
  noncomm_ring

theorem primitive_five_sign_square :
    ∀ x : ZMod 5, x * x = 1 → ∃ y : ZMod 5, x = y * y := by
  decide

/-- A Gram matrix having an isotropic half-dimensional subspace has square
determinant over F5 in a basis extending that subspace. -/
theorem primitive_five_hyperbolic_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C D : Matrix ι ι (ZMod 5)) :
    IsSquare (Matrix.fromBlocks (0 : Matrix ι ι (ZMod 5)) C C.transpose D).det := by
  let S : Matrix (ι ⊕ ι) (ι ⊕ ι) (ZMod 5) :=
    Matrix.fromBlocks (0 : Matrix ι ι (ZMod 5)) 1 1 0
  let M : Matrix (ι ⊕ ι) (ι ⊕ ι) (ZMod 5) := Matrix.fromBlocks 0 C C.transpose D
  have hs : S * S = 1 := by
    simp [S, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hm : M * S = Matrix.fromBlocks C 0 D C.transpose := by
    simp [M, S, Matrix.fromBlocks_multiply]
  have hsdet : S.det * S.det = 1 := by
    rw [← Matrix.det_mul, hs, Matrix.det_one]
  have hmdet : M.det * S.det = C.det * C.det := by
    rw [← Matrix.det_mul, hm, Matrix.det_fromBlocks_zero₁₂, Matrix.det_transpose]
  obtain ⟨y, hy⟩ := primitive_five_sign_square S.det hsdet
  change IsSquare M.det
  refine ⟨C.det * y, ?_⟩
  calc
    M.det = M.det * (S.det * S.det) := by rw [hsdet, mul_one]
    _ = C.det * C.det * S.det := by rw [← mul_assoc, hmdet]
    _ = (C.det * y) * (C.det * y) := by rw [hy]; ring

/-- The invariant companion plane has nonsquare determinant. -/
theorem primitive_five_plane_det :
    ∀ b : ZMod 5, b ≠ 0 → ∀ x : ZMod 5, 3 * b * b ≠ x * x := by
  decide

/-- Direct finite-field certificate of anisotropy of the companion plane. -/
theorem primitive_five_plane_anisotropic :
    ∀ b : ZMod 5, b ≠ 0 → ∀ x y : ZMod 5,
      (-2 * b) * x * x + 2 * b * x * y + (-2 * b) * y * y = 0 →
      x = 0 ∧ y = 0 := by
  decide

/-- A pair of identical local operators always admits an unrestricted root. -/
theorem primitive_pair_square {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι K) :
    Matrix.fromBlocks (0 : Matrix ι ι K) B 1 0 *
      Matrix.fromBlocks (0 : Matrix ι ι K) B 1 0 =
      Matrix.fromBlocks B 0 0 B := by
  simp [Matrix.fromBlocks_multiply]

end Erdos552

#print axioms Erdos552.primitive_image_isotropic
#print axioms Erdos552.primitive_power_self_adjoint
#print axioms Erdos552.primitive_five_sign_square
#print axioms Erdos552.primitive_five_hyperbolic_det
#print axioms Erdos552.primitive_five_plane_det
#print axioms Erdos552.primitive_five_plane_anisotropic
#print axioms Erdos552.primitive_pair_square
