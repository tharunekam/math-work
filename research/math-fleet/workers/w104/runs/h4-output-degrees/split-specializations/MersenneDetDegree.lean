module
public import FleetResearch.W104.A401119.MersennePrincipalMinors
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

@[expose] public section
namespace A401119.MersenneDetDegree
open A401119.MersennePrincipalMinors Polynomial Finset Matrix
variable {K : Type*} [Field K] {m : ℕ}

noncomputable def charPoly (A : Matrix (Fin m) (Fin m) K) : K[X] :=
  (A.map (Polynomial.C : K →+* K[X])+diagonal (fun i : Fin m => (X : K[X])^(2^i.val))).det

theorem mask_empty (m : ℕ) : mask (∅ : Finset (Fin m))=2^m-1 := by
  have h (n : ℕ) : (∑ j ∈ range n, 2^j)+1=2^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, pow_succ]; omega
  simp only [mask, compl_empty, Fin.sum_univ_eq_sum_range]
  have := h m
  omega

theorem mask_le (s : Finset (Fin m)) : mask s≤2^m-1 := by
  rw [← mask_empty]
  unfold mask
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · simp
  · intros; exact Nat.zero_le _

theorem mask_univ (m : ℕ) : mask (univ : Finset (Fin m))=0 := by simp [mask]

theorem poly_monic (A : Matrix (Fin m) (Fin m) K) : IsMonicOfDegree (charPoly A) (2^m-1) := by
  classical
  rw [isMonicOfDegree_iff]
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    unfold charPoly
    rw [det_add_diagonal,Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro s _
    rw [Finset.prod_pow_eq_pow_sum, mul_comm]
    change (_ * X^(mask s)).coeff j = 0
    rw [coeff_mul_X_pow']
    split_ifs with hc
    · have he : j-mask s ≠ 0 := by have := mask_le s; omega
      have hdet :
          ((A.map (Polynomial.C : K →+* K[X])).submatrix (Subtype.val : s → Fin m)
            (Subtype.val : s → Fin m)).det =
          Polynomial.C ((A.submatrix (Subtype.val : s → Fin m)
            (Subtype.val : s → Fin m)).det) := (RingHom.map_det Polynomial.C _).symm
      rw [hdet, coeff_C, if_neg he]
    · rfl
  · rw [← mask_empty m]
    exact (binary_coefficient A ∅).trans Matrix.det_isEmpty

theorem eval_charPoly (A : Matrix (Fin m) (Fin m) K) (y : K) :
    (charPoly A).eval y=(A+diagonal (fun i : Fin m => y^(2^i.val))).det := by
  classical
  change (evalRingHom y) _ = _
  unfold charPoly
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases he : i=j <;> simp [Matrix.add_apply, Matrix.map_apply, Matrix.diagonal_apply, he]

theorem proper_minor_vanishes (A : Matrix (Fin m) (Fin m) K)
    (hp : charPoly A=X^(2^m-1)-1) (s : Finset (Fin m)) (hs : s≠∅) (hu : s≠univ) :
    (A.submatrix (Subtype.val : s → Fin m) (Subtype.val : s → Fin m)).det=0 := by
  have hmax := (mask_injective m).ne hs
  rw [mask_empty] at hmax
  have hmin := (mask_injective m).ne hu
  rw [mask_univ] at hmin
  have h : (charPoly A).coeff (mask s) = _ := binary_coefficient A s
  rw [← h, hp, coeff_sub, coeff_X_pow, coeff_one]
  simp [hmin, hmax]

#print axioms mask_empty
#print axioms poly_monic
#print axioms eval_charPoly
#print axioms proper_minor_vanishes
end A401119.MersenneDetDegree
