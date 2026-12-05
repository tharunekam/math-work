module
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Combinatorics.Colex

@[expose] public section

namespace A401119.MersennePrincipalMinors

open Matrix Finset Polynomial
open scoped BigOperators Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Expansion by all principal minors with a separate weight in every diagonal entry. -/
theorem det_add_diagonal (A : Matrix ι ι R) (w : ι → R) :
    (A+Matrix.diagonal w).det =
      ∑ s : Finset ι, (∏ i ∈ sᶜ, w i)*
          (A.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det := by
  classical
  let D := (Matrix.detRowAlternating : (ι → R) [⋀^ι]→ₗ[R] R)
  change D ((fun i => A i) + (fun i => Matrix.diagonal w i)) = _
  rw [D.map_add_univ]
  apply Finset.sum_congr rfl
  intro s _
  have hs :
      s.piecewise (fun i => A i) (fun i => Matrix.diagonal w i) =
        fun i => (if i ∈ sᶜ then w i else 1) •
          (s.piecewise A (1 : Matrix ι ι R) i) := by
    funext i j
    by_cases hi : i ∈ s
    · simp [Finset.piecewise,hi]
    · simp [Finset.piecewise,hi,Matrix.diagonal_apply,Matrix.one_apply,mul_ite]
  rw [hs,D.map_smul_univ,Finset.prod_ite_mem_eq,smul_eq_mul]
  congr 1
  exact Matrix.det_piecewise_one_eq_submatrix_det A s

/-- Binary place values distinguish all choices of diagonal entries in the determinant. -/
def mask {m : ℕ} (s : Finset (Fin m)) : ℕ := ∑ i ∈ sᶜ, 2^(i:ℕ)

theorem mask_injective (m : ℕ) : Function.Injective (@mask m) := by
  intro s t h
  have hmap : sᶜ.map Fin.valEmbedding = tᶜ.map Fin.valEmbedding := by
    apply Finset.geomSum_injective (by decide : 2≤2)
    simpa [mask] using h
  have hc : sᶜ=tᶜ := Finset.map_injective Fin.valEmbedding hmap
  simpa using congrArg (fun u : Finset (Fin m) => uᶜ) hc

/-- Coefficients of a single-variable Dickson-type determinant read its individual minors. -/
theorem binary_coefficient {m : ℕ} (A : Matrix (Fin m) (Fin m) R) (s : Finset (Fin m)) :
    ((A.map (Polynomial.C : R →+* R[X])+
      Matrix.diagonal (fun i : Fin m => (X : R[X])^(2^(i:ℕ)))).det).coeff (mask s) =
      (A.submatrix (Subtype.val : s → Fin m) (Subtype.val : s → Fin m)).det := by
  classical
  rw [det_add_diagonal, Polynomial.finsetSum_coeff]
  have term (u : Finset (Fin m)) :
      (∏ i ∈ uᶜ, (X : R[X])^(2^(i:ℕ))) *
        (((A.map (Polynomial.C : R →+* R[X])).submatrix (Subtype.val : u → Fin m)
          (Subtype.val : u → Fin m)).det) =
      monomial (mask u) ((A.submatrix (Subtype.val : u → Fin m)
          (Subtype.val : u → Fin m)).det) := by
    rw [Finset.prod_pow_eq_pow_sum, mul_comm, ← Polynomial.C_mul_X_pow_eq_monomial]
    congr 1
    exact (RingHom.map_det Polynomial.C _).symm
  simp_rw [term,Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s), if_pos rfl]
  intro t _ hne
  exact if_neg ((mask_injective m).ne hne)

#print axioms det_add_diagonal
#print axioms mask_injective
#print axioms binary_coefficient
end A401119.MersennePrincipalMinors
