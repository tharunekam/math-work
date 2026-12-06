import W863MacaulayDeterminant
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.Tactic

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

/-- Stars and bars counts the degree-D rows, including degree zero. -/
theorem degreeIndex_card (n D : ℕ) [Fintype (DegreeIndex n D)] :
    Fintype.card (DegreeIndex n D) = (n+D).choose D := by
  let e : Sym (Fin (n+1)) D ≃ DegreeIndex n D := Sym.equivNatSum (Fin (n+1)) D
  rw [← Fintype.card_congr e, Sym.card_sym_eq_choose, Fintype.card_fin]
  rw [show n + 1 + D - 1 = n + D by omega]

/-- The explicit geometric certificate has a binomial bound on its degree. -/
theorem bounded_neighborhood {n k D : ℕ} {P : Set (Poly n)} (good : Parameters n k)
    (spans : ∀ r : DegreeIndex n D, ∃ w : Column P k D →₀ ℂ,
      Finsupp.linearCombination ℂ (columnValue good) w = MvPolynomial.monomial r.val 1) :
    ∃ p : MvPolynomial (Fin (k+1) × Fin (n+1)) ℂ,
      p.totalDegree ≤ (n+D).choose D ∧ MvPolynomial.eval good p = 1 ∧ p ≠ 0 ∧
      ∀ u : Parameters n k, MvPolynomial.eval u p ≠ 0 → ∀ q : Fin (n+1),
        (MvPolynomial.X q : Poly n)^D ∈ augmentedIdeal P u := by
  classical
  letI : Fintype (DegreeIndex n D) := Fintype.ofFinite _
  obtain ⟨w, hw⟩ := normalized_witness good spans
  obtain ⟨norm, ne, region⟩ := certificate_spans entry w good hw
  have deg := (certificate_degree w).trans_eq (degreeIndex_card n D)
  exact ⟨certificate entry w, deg, norm, ne, fun u hu =>
    powers_mem_of_surjective u (region u hu)⟩

end W863CertificateDegree
