import PhysicalMinorDivisors

/-! Removing the literal through-apex columns from an already selected
physical minor. Their rows form signed diagonal pivots. -/
namespace W112.PhysicalApexPivots

open OMA.S_mo_364725 W112.DualShape
open W112.FinitePhysicalSelection W112.PhysicalIncidenceMatrix W112.AmbientUnitMinor
open W112.DualPhysicalSurjectivity (fullDual)

theorem det_after_pivots {R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix R R ℤ) (P : R → Prop) [DecidablePred P] (w : Subtype P → ℤ)
    (col : ∀ (i : R) (j : Subtype P), A i j.val = if i=j.val then w j else 0) :
    A.det = (∏ i, w i) * (A.submatrix
      (fun i : {r // ¬P r} => i.val) (fun i : {r // ¬P r} => i.val)).det := by
  classical
  let e := Equiv.sumCompl P
  let upper := A.submatrix (fun i : Subtype P => i.val) (fun i : {r // ¬P r} => i.val)
  let residual := A.submatrix (fun i : {r // ¬P r} => i.val) (fun i : {r // ¬P r} => i.val)
  have blocks : A.submatrix e e = Matrix.fromBlocks (Matrix.diagonal w) upper 0 residual := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change A i.val j.val = Matrix.diagonal w i j
        rw [col i.val j]
        by_cases same : i = j
        · subst j
          simp
        · have diff : i.val ≠ j.val := fun h => same (Subtype.ext h)
          simp [Matrix.diagonal,same,diff]
      | inr j => rfl
    | inr i =>
      cases j with
      | inl j =>
        change A i.val j.val = 0
        have diff : i.val ≠ j.val := fun h => i.property (h ▸ j.property)
        rw [col i.val j,if_neg diff]
      | inr j => rfl
  calc
    A.det = (A.submatrix e e).det := (Matrix.det_submatrix_equiv_self e A).symm
    _ = _ := by rw [blocks,Matrix.det_fromBlocks_zero₂₁,Matrix.det_diagonal]

variable {m p : ℕ}

theorem cone_entry (a : Fin m) (Y : Family m) (p : ℕ)
    (r j : Ridge a p) (t : Chamber Y p) (ht : insert a j.val = t.val) :
    matrix a Y p r t = if r=j then sgn t.val a else 0 := by
  classical
  by_cases same : r=j
  · subst j
    rw [if_pos rfl]
    exact actual_incidence a Y p r t a r.property.2 ht
  · rw [if_neg same]
    apply missing_incidence
    intro subset
    have smaller : r.val ⊆ j.val := by
      intro v hv
      have hit := subset hv
      rw [←ht] at hit
      rcases Finset.mem_insert.mp hit with eq | old
      · exact False.elim (r.property.2 (eq ▸ hv))
      · exact old
    have sizes : j.val.card ≤ r.val.card := by rw [j.property.1,r.property.1]
    exact same (Subtype.ext (Finset.eq_of_subset_of_card_le smaller sizes))

/-- The remaining matrix still uses original signed incidences on each
original residual row and column. -/
theorem prescribed_apex_det (a : Fin m) (Y : Family m) (p : ℕ)
    (k : Ridge a p ↪ Chamber Y p)
    (P : Ridge a p → Prop) [DecidablePred P]
    (cone : ∀ j : Subtype P, insert a j.val.val = (k j.val).val) :
    ((matrix a Y p).submatrix id k).det = (∏ j : Subtype P, sgn (k j.val).val a) *
      ((matrix a Y p).submatrix (fun i : {r // ¬P r} => i.val)
        (fun j : {r // ¬P r} => k j.val)).det := by
  apply det_after_pivots ((matrix a Y p).submatrix id k) P (fun j => sgn (k j.val).val a)
  intro i j
  exact cone_entry a Y p i j.val (k j.val) (cone j)

theorem extension_of_prescribed_apex {n : ℕ} {X : Family m}
    (dim : m = n+(p+1)+2) (hn : 0 < n) (a : Fin m) (cx : IsComplex X)
    (dx : HasDim X n) (vx : ∀ v : Fin m, {v} ∈ X)
    (k : Ridge a p ↪ Chamber (fullDual X) p)
    (P : Ridge a p → Prop) [DecidablePred P]
    (cone : ∀ j : Subtype P, insert a j.val.val = (k j.val).val)
    (unit : IsUnit (((matrix a (fullDual X) p).submatrix
      (fun i : {r // ¬P r} => i.val) (fun j : {r // ¬P r} => k j.val)).det)) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m, s.card=n → s ∈ Y := by
  apply (W112.PhysicalMinorDivisors.board_extension_iff_ambient dim hn a cx dx vx).mpr
  refine ⟨k,Int.isUnit_eq_one_or ?_⟩
  rw [prescribed_apex_det a (fullDual X) p k P cone]
  apply IsUnit.mul _ unit
  let w (j : Subtype P) := sgn (k j.val).val a
  have square (j : Subtype P) : w j * w j = 1 := by
    have u : IsUnit (w j) := by
      unfold w sgn
      exact (isUnit_one.neg).pow _
    rcases Int.isUnit_eq_one_or u with h | h <;> simp [h]
  have prodSquare : (∏ i, w i) * (∏ i, w i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    simp only [square, Finset.prod_const_one]
  exact ⟨⟨∏ i, w i, ∏ i, w i, prodSquare, prodSquare⟩, rfl⟩

end W112.PhysicalApexPivots
