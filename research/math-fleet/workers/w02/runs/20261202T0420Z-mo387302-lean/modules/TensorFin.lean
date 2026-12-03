import TensorGrowth
import DyadicSeed
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex

noncomputable section

namespace MO387302
open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

abbrev Triple (n : ℕ) := (Fin n × Fin n) × Fin n

def cubeIndex (n : ℕ) : Triple n ≃ Fin (n * n * n) :=
  ((finProdFinEquiv : Fin n × Fin n ≃ Fin (n*n)).prodCongr (Equiv.refl (Fin n))).trans
    finProdFinEquiv

def cubeReindex (n : ℕ) := Matrix.reindexAlgEquiv ℝ ℝ (cubeIndex n)

def cubeMatrix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :=
  cubeReindex n ((C ⊗ₖ C) ⊗ₖ C)

@[simp] theorem cubeReindex_entry {n : ℕ} (A : Matrix (Triple n) (Triple n) ℝ) (i j : Triple n) :
    cubeReindex n A (cubeIndex n i) (cubeIndex n j) = A i j := by
  change A ((cubeIndex n).symm ((cubeIndex n) i)) ((cubeIndex n).symm ((cubeIndex n) j)) = _
  simp

theorem cubeReindex_transpose {n : ℕ} (A : Matrix (Triple n) (Triple n) ℝ) :
    cubeReindex n A.transpose = (cubeReindex n A).transpose := rfl

theorem cubeReindex_norm {n : ℕ} (A : Matrix (Triple n) (Triple n) ℝ) :
    ‖cubeReindex n A‖ = ‖A‖ := norm_submatrix_equiv_eq (cubeIndex n).symm A

theorem cubeReindex_sym {n : ℕ} (A : Matrix (Triple n) (Triple n) ℝ) :
    cubeReindex n (symM A) = symM (cubeReindex n A) := by
  simp only [symM, map_smul, map_add, cubeReindex_transpose]

theorem cubeReindex_skew {n : ℕ} (A : Matrix (Triple n) (Triple n) ℝ) :
    cubeReindex n (skewM A) = skewM (cubeReindex n A) := by
  simp only [skewM, map_smul, map_sub, cubeReindex_transpose]

private theorem cubeIndex_mono {n : ℕ} {a b : Triple n}
    (h1 : a.1.1 ≤ b.1.1) (h2 : a.1.2 ≤ b.1.2) (h3 : a.2 ≤ b.2) :
    cubeIndex n a ≤ cubeIndex n b := by
  change a.2.val + n * (a.1.2.val + n*a.1.1.val) ≤ b.2.val + n * (b.1.2.val + n*b.1.1.val)
  exact Nat.add_le_add h3 (Nat.mul_le_mul_left _ (Nat.add_le_add h2 (Nat.mul_le_mul_left _ h1)))

theorem cubeMatrix_lower {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hc : C.IsLowerTriangular) :
    (cubeMatrix C).IsLowerTriangular := by
  intro i j
  obtain ⟨i,rfl⟩ := (cubeIndex n).surjective i
  obtain ⟨j,rfl⟩ := (cubeIndex n).surjective j
  intro hij
  change cubeIndex n i < cubeIndex n j at hij
  simp only [cubeMatrix, cubeReindex_entry, kroneckerMap_apply]
  by_cases h1 : j.1.1 ≤ i.1.1
  · by_cases h2 : j.1.2 ≤ i.1.2
    · by_cases h3 : j.2 ≤ i.2
      · exact (hij.not_ge (cubeIndex_mono h1 h2 h3)).elim
      · rw [hc (lt_of_not_ge h3), mul_zero]
    · rw [hc (lt_of_not_ge h2), mul_zero, zero_mul]
  · rw [hc (lt_of_not_ge h1), zero_mul, zero_mul]

theorem cubeMatrix_diag {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hc : ∀ i, C i i = 1) :
    ∀ i, cubeMatrix C i i = 1 := by
  intro i
  obtain ⟨i,rfl⟩ := (cubeIndex n).surjective i
  simp [cubeMatrix, kroneckerMap_apply, hc]

theorem cubeReindex_close {n : ℕ} (B R : Matrix (Triple n) (Triple n) ℝ) :
    ‖cubeReindex n R * cubeReindex n B * (cubeReindex n R).transpose - 1‖ =
      ‖R*B*R.transpose-1‖ := by
  rw [← cubeReindex_norm (R*B*R.transpose-1)]
  simp only [map_sub, map_mul, map_one, cubeReindex_transpose]

theorem cubeMatrix_quotient {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    ‖symM (cubeMatrix C)‖ = ‖symM ((C ⊗ₖ C) ⊗ₖ C)‖ := by
  rw [cubeMatrix, ← cubeReindex_sym, cubeReindex_norm]


/-- All data needed for lower whitening and the two-channel gauge, in the ordinary order on Fin. -/
theorem cube_fin_certificate {n : ℕ} [NeZero n]
    (C S : Matrix (Fin n) (Fin n) ℝ) (hl : C.IsLowerTriangular) (hd : ∀ i, C i i = 1)
    (hS : IsUnit S) (hH : S * symM C * S.transpose = 1)
    (hK : ‖S * skewM C * S.transpose‖ ≤ 1/31)
    (x : Fin n → ℝ) (hx : x ≠ 0) (v : ℝ) (hv : 0 ≤ v)
    (hq : v * (x ⬝ᵥ x) ≤ x ⬝ᵥ C *ᵥ x) :
    let B := cubeMatrix C
    B.IsLowerTriangular ∧ (∀ i, B i i = 1) ∧ (symM B).PosDef ∧
      (∀ T, T * symM B * T.transpose = 1 → ‖T * skewM B * T.transpose‖ < 1/2) ∧
      v^3 ≤ ‖symM B‖ := by
  obtain ⟨hp, hw, hq3⟩ := tensor_cube_certificate C S hS hH hK x hx v hv hq
  refine ⟨cubeMatrix_lower hl, cubeMatrix_diag hd, ?_, ?_, (cubeMatrix_quotient C).symm ▸ hq3⟩
  · rw [cubeMatrix, ← cubeReindex_sym]
    exact hp.submatrix (cubeIndex n).symm.injective
  · intro T hT
    obtain ⟨T,rfl⟩ := (cubeReindex n).surjective T
    have hT' : T * symM ((C ⊗ₖ C) ⊗ₖ C) * T.transpose = 1 := by
      apply (cubeReindex n).injective
      simpa only [map_mul, map_one, cubeReindex_sym, cubeReindex_transpose, cubeMatrix] using hT
    have he := hw T hT'
    rw [← cubeReindex_norm (T * skewM ((C ⊗ₖ C) ⊗ₖ C) * T.transpose)] at he
    simpa only [map_mul, cubeReindex_skew, cubeReindex_transpose, cubeMatrix] using he


/-- A unit lower triangular amplifier, with dimension and quantitative estimates. -/
theorem exists_finite_amplifier (k : ℕ) (hk : 1 ≤ k) :
    let n := 2^(k^2)
    ∃ B : Matrix (Fin (n*n*n)) (Fin (n*n*n)) ℝ,
      B.IsLowerTriangular ∧ (∀ i, B i i = 1) ∧ (symM B).PosDef ∧
      (∀ T, T*symM B*T.transpose = 1 → ‖T*skewM B*T.transpose‖ < 1/2) ∧
      (1 + (k:ℝ)/64)^3 ≤ ‖symM B‖ := by
  let n := 2^(k^2)
  have : NeZero n := ⟨by dsimp [n]; positivity⟩
  obtain ⟨C,hl,hd,_,⟨S,hS,hH,hK⟩,x,hx,hq⟩ := Dyadic.exists_seed k hk
  exact ⟨cubeMatrix C, @cube_fin_certificate n inferInstance C S hl hd hS hH hK x hx
    (1+(k:ℝ)/64) (by positivity) hq⟩

end MO387302
