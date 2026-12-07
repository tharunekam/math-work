import W863Macaulay
import W863SpanningDeterminant

/-!
# Polynomial coefficient certificates for the hyperplane tuple

The coefficient of a fixed equation column is constant in the tuple.
For a hyperplane column the coefficient is a linear polynomial in the
coordinates of that hyperplane. Thus a spanning certificate in one degree
persists wherever its determinant is nonzero.
-/

namespace W863MacaulayDeterminant

open W863Macaulay W863SpanningDeterminant
open scoped BigOperators

/-- Coefficients of the degree-`D` columns as polynomials in the hyperplane parameters. -/
noncomputable def entry {n k D : ℕ} {P : Set (Poly n)} :
    Column P k D → DegreeIndex n D → MvPolynomial (Fin (k + 1) × Fin (n + 1)) ℂ
  | .equation g m _ _ _ _ _ _, r => MvPolynomial.C (MvPolynomial.coeff r.val (m * g))
  | .plane j m _ _ _, r => ∑ i : Fin (n + 1),
      MvPolynomial.X (j, i) * MvPolynomial.C (MvPolynomial.coeff r.val (m * MvPolynomial.X i))

theorem eval_entry {n k D : ℕ} {P : Set (Poly n)} (u : Parameters n k)
    (a : Column P k D) (r : DegreeIndex n D) :
    MvPolynomial.eval u (entry a r) = MvPolynomial.coeff r.val (columnValue u a) := by
  cases a with
  | equation g m hg dg dm hgd hmd hs => exact MvPolynomial.eval_C (f := u) _
  | plane j m dm hmd hs =>
    change MvPolynomial.eval u (∑ i : Fin (n + 1),
      MvPolynomial.X (j, i) * MvPolynomial.C (MvPolynomial.coeff r.val (m * MvPolynomial.X i))) =
      MvPolynomial.coeff r.val (m * linearForm (fun i => u (j, i)))
    rw [map_sum, linearForm, Finset.mul_sum, MvPolynomial.coeff_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, mul_left_comm m,
      MvPolynomial.coeff_C_mul]

theorem specialize_coeff {n k D : ℕ} {P : Set (Poly n)} (u : Parameters n k)
    (w : Column P k D →₀ ℂ) (r : DegreeIndex n D) :
    specialize entry u w r =
      MvPolynomial.coeff r.val (Finsupp.linearCombination ℂ (columnValue u) w) := by
  classical
  simp only [specialize, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
    Pi.smul_apply, eval_entry, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul]

/-- Surjectivity of the evaluated matrix represents each homogeneous polynomial
as an actual polynomial combination, including its coefficients outside degree `D`. -/
theorem represent_homogeneous {n k D : ℕ} {P : Set (Poly n)} (u : Parameters n k)
    (hsurj : Function.Surjective (specialize (entry (P := P) (D := D)) u))
    (f : Poly n) (hf : f.IsHomogeneous D) :
    ∃ w : Column P k D →₀ ℂ, Finsupp.linearCombination ℂ (columnValue u) w = f := by
  classical
  obtain ⟨w, hw⟩ := hsurj (fun r : DegreeIndex n D => MvPolynomial.coeff r.val f)
  refine ⟨w, ?_⟩
  have hcomb : (Finsupp.linearCombination ℂ (columnValue u) w).IsHomogeneous D := by
    change (∑ a ∈ w.support, w a • columnValue u a) ∈
      MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ D
    apply Submodule.sum_mem
    intro a _
    exact (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ D).smul_mem _ (columnValue_homogeneous u a)
  apply MvPolynomial.ext
  intro e
  by_cases he : e.degree = D
  · let r : DegreeIndex n D := ⟨e, he⟩
    exact (specialize_coeff u w r).symm.trans (congrFun hw r)
  · exact (hcomb.coeff_eq_zero he).trans (hf.coeff_eq_zero he).symm

private theorem column_mem {n k D : ℕ} {P : Set (Poly n)} (u : Parameters n k)
    (a : Column P k D) :
    columnValue u a ∈ augmentedIdeal P u := by
  cases a with
  | equation g m hg dg dm hgd hmd hs =>
    exact Ideal.mul_mem_left _ m (Ideal.subset_span (Or.inl hg))
  | plane j m dm hmd hs =>
    exact Ideal.mul_mem_left _ m (Ideal.subset_span (Or.inr ⟨j, rfl⟩))

/-- All coordinate powers of the selected degree belong to the specialized ideal. -/
theorem powers_mem_of_surjective {n k D : ℕ} {P : Set (Poly n)} (u : Parameters n k)
    (hsurj : Function.Surjective (specialize (entry (P := P) (D := D)) u))
    (q : Fin (n + 1)) :
    (MvPolynomial.X q : Poly n) ^ D ∈ augmentedIdeal P u := by
  classical
  let I := augmentedIdeal P u
  obtain ⟨w, hw⟩ := represent_homogeneous u hsurj ((MvPolynomial.X q : Poly n) ^ D)
    (MvPolynomial.isHomogeneous_X_pow q D)
  rw [← hw]
  change (∑ a ∈ w.support, w a • columnValue u a) ∈ I
  apply I.sum_mem
  intro a _
  rw [MvPolynomial.smul_eq_C_mul]
  exact I.mul_mem_left _ (column_mem u a)

/-- Monomial identities give a finite right-inverse witness at the original tuple. -/
theorem normalized_witness {n k D : ℕ} {P : Set (Poly n)}
    [DecidableEq (DegreeIndex n D)] (good : Parameters n k)
    (hgood : ∀ r : DegreeIndex n D, ∃ w : Column P k D →₀ ℂ,
      Finsupp.linearCombination ℂ (columnValue good) w = MvPolynomial.monomial r.val 1) :
    ∃ w : DegreeIndex n D → (Column P k D →₀ ℂ),
      valueMatrix (specialize entry good) w = 1 := by
  classical
  let w : DegreeIndex n D → (Column P k D →₀ ℂ) := fun j => Classical.choose (hgood j)
  refine ⟨w, ?_⟩
  ext i j
  change specialize entry good (w j) i = (1 : Matrix (DegreeIndex n D) (DegreeIndex n D) ℂ) i j
  rw [specialize_coeff, Classical.choose_spec (hgood j)]
  by_cases h : i = j
  · subst j
    simp
  · have hv : j.val ≠ i.val := fun eq => h (Subtype.ext eq.symm)
    rw [MvPolynomial.coeff_monomial, if_neg hv, Matrix.one_apply_ne h]

/-- The monomial identities at the original tuple give a single determinant whose
nonvanishing forces every coordinate power into the equation and hyperplane ideal. -/
theorem neighborhood_of_spanning {n k D : ℕ} {P : Set (Poly n)} (good : Parameters n k)
    (hgood : ∀ r : DegreeIndex n D, ∃ w : Column P k D →₀ ℂ,
      Finsupp.linearCombination ℂ (columnValue good) w = MvPolynomial.monomial r.val 1) :
    ∃ p : MvPolynomial (Fin (k + 1) × Fin (n + 1)) ℂ,
      MvPolynomial.eval good p = 1 ∧ p ≠ 0 ∧
      ∀ u : Parameters n k, MvPolynomial.eval u p ≠ 0 → ∀ q : Fin (n + 1),
        (MvPolynomial.X q : Poly n) ^ D ∈ augmentedIdeal P u := by
  classical
  let : Fintype (DegreeIndex n D) := Fintype.ofFinite _
  obtain ⟨w, hbase⟩ := normalized_witness good hgood
  obtain ⟨h1, hn, hspan⟩ := certificate_spans entry w good hbase
  exact ⟨certificate entry w, h1, hn, fun u hu q =>
    powers_mem_of_surjective u (hspan u hu) q⟩

end W863MacaulayDeterminant
