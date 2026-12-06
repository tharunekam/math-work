import W863MacaulayDeterminant
import Mathlib.Algebra.MvPolynomial.Degrees

/-! # Degree bounds for the hyperplane determinant certificate -/

namespace W863CertificateDegree

open W863Macaulay W863SpanningDeterminant W863MacaulayDeterminant
open scoped BigOperators

/-- A determinant of a square matrix of affine-linear entries has total degree
at most the number of rows. Integer permutation signs have degree zero. -/
theorem det_degree {I P : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I (MvPolynomial P ℂ))
    (bound : ∀ i j, (A i j).totalDegree ≤ 1) :
    A.det.totalDegree ≤ Fintype.card I := by
  classical
  have scalar (z : ℤ) : (z : MvPolynomial P ℂ).totalDegree = 0 := by
    have eq : (z : MvPolynomial P ℂ) = MvPolynomial.C (z : ℂ) :=
      (map_intCast (MvPolynomial.C : ℂ →+* MvPolynomial P ℂ) z).symm
    rw [eq, MvPolynomial.totalDegree_C]
  rw [Matrix.det_apply']
  apply MvPolynomial.totalDegree_finsetSum_le
  intro perm _
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [scalar, zero_add]
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  calc
    (∑ i, (A (perm i) i).totalDegree) ≤ ∑ _ : I, 1 :=
      Finset.sum_le_sum fun i _ => bound (perm i) i
    _ = Fintype.card I := by simp

/-- Each varying coefficient is affine linear even if column multipliers have
large polynomial degree in the homogeneous coordinates. -/
theorem entry_degree {n k D : ℕ} {P : Set (Poly n)} (c : Column P k D)
    (r : DegreeIndex n D) : (entry c r).totalDegree ≤ 1 := by
  cases c with
  | equation g m hg dg dm hhg hhm hs =>
    change (MvPolynomial.C _ : MvPolynomial (Fin (k+1) × Fin (n+1)) ℂ).totalDegree ≤ 1
    simpa only [MvPolynomial.totalDegree_C] using (show (0 : ℕ) ≤ 1 by decide)
  | plane j m dm hhm hs =>
    unfold entry
    apply MvPolynomial.totalDegree_finsetSum_le
    intro i _
    apply (MvPolynomial.totalDegree_mul _ _).trans
    rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C, Nat.add_zero]

/-- Constant finite linear combinations preserve the entry degree bound. -/
theorem witness_entry_degree {n k D : ℕ} {P : Set (Poly n)}
    (w : DegreeIndex n D → (Column P k D →₀ ℂ)) (i j : DegreeIndex n D) :
    ((witnessMatrix entry w) i j).totalDegree ≤ 1 := by
  classical
  change ((w j).sum fun a c => MvPolynomial.C c * entry a i).totalDegree ≤ 1
  unfold Finsupp.sum
  apply MvPolynomial.totalDegree_finsetSum_le
  intro a _
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact entry_degree a i

theorem certificate_degree {n k D : ℕ} {P : Set (Poly n)}
    [Fintype (DegreeIndex n D)] [DecidableEq (DegreeIndex n D)]
    (w : DegreeIndex n D → (Column P k D →₀ ℂ)) :
    (certificate entry w).totalDegree ≤ Fintype.card (DegreeIndex n D) :=
  det_degree (witnessMatrix entry w) (witness_entry_degree w)

end W863CertificateDegree
