import CodimTree

/-!
# The integral determinant on the actual oriented faces

Columns are the old top simplices, and rows are the omitted ridges. The entry
is the registered boundary of the oriented unit chain of that column,
evaluated on the row. A square indexing is supplied by an equivalence, whose
existence also follows from unique integral omitted-coordinate filling.
-/

namespace W112.CodimTree

open OMA.S_mo_364725 W112.RelativeChains

variable {m : ℕ}

def physicalTopFaces (X : Family m) (p : ℕ) : Family m :=
  X.filter (fun s => s.card = (p + 2) + 1)

def physicalTopMatrix (X Q : Family m) (p : ℕ) :
    Matrix (↥Q) (↥(physicalTopFaces X p)) ℤ :=
  fun r t => bd (fun s => if (t : Face m) = s then 1 else 0) r

/-- On deletion of one vertex the entry is the canonical orientation sign. -/
theorem physicalTopMatrix_insert (X Q : Family m) (p : ℕ) (r : ↥Q)
    (t : ↥(physicalTopFaces X p)) (v : Fin m) (hv : v ∉ (r : Face m))
    (ht : (t : Face m) = insert v (r : Face m)) :
    physicalTopMatrix X Q p r t = sgn (t : Face m) v := by
  change bd (fun s => if (t : Face m) = s then (1 : ℤ) else 0) r = _
  rw [ht]
  exact OMA.R_mo_364725_R2.bd_unit_insert (r : Face m) hv

/-- A ridge outside a top face has zero coefficient in that column. -/
theorem physicalTopMatrix_zero_of_not_subset (X Q : Family m) (p : ℕ) (r : ↥Q)
    (t : ↥(physicalTopFaces X p)) (h : ¬ (r : Face m) ⊆ (t : Face m)) :
    physicalTopMatrix X Q p r t = 0 := by
  by_contra hn
  exact h (OMA.R_mo_364725_R2.bd_unit_support hn).1

private def extendCoeffs (F : Family m) (x : (↥F) → ℤ) (s : Face m) : ℤ :=
  if h : s ∈ F then x ⟨s, h⟩ else 0

private theorem extend_mem (F : Family m) (x : (↥F) → ℤ) (t : ↥F) :
    extendCoeffs F x t = x t := by
  simp [extendCoeffs, t.property]

private theorem extend_chain (X : Family m) (p : ℕ) (x : (↥(physicalTopFaces X p)) → ℤ) :
    IsChain X (p + 2) (extendCoeffs (physicalTopFaces X p) x) := by
  intro s hn
  by_cases h : s ∈ physicalTopFaces X p
  · exact Finset.mem_filter.mp h
  · exact False.elim (hn (by simp [extendCoeffs, h]))

private theorem extend_chain_coords (X : Family m) (p : ℕ) {u : Face m → ℤ}
    (hu : IsChain X (p + 2) u) :
    extendCoeffs (physicalTopFaces X p) (fun t => u t) = u := by
  funext s
  by_cases h : s ∈ physicalTopFaces X p
  · simp [extendCoeffs, h]
  · have hz : u s = 0 := by
      by_contra hn
      exact h (Finset.mem_filter.mpr (hu s hn))
    simp [extendCoeffs, h, hz]

private theorem sum_unit_coeffs (F : Family m) (x : (↥F) → ℤ) (s : Face m) :
    (∑ t : ↥F, (if (t : Face m) = s then (1 : ℤ) else 0) * x t) =
      extendCoeffs F x s := by
  classical
  by_cases h : s ∈ F
  · let k : ↥F := ⟨s, h⟩
    have he (t : ↥F) : (t : Face m) = s ↔ t = k := by
      constructor
      · exact fun hh => Subtype.ext hh
      · rintro rfl
        rfl
    simp only [he, ite_mul, one_mul, zero_mul]
    simp [extendCoeffs, h, k]
  · have he (t : ↥F) : (t : Face m) ≠ s := fun hh => h (hh ▸ t.property)
    simp [he, extendCoeffs, h]

private theorem physical_mulVec (X Q : Family m) (p : ℕ)
    (x : (↥(physicalTopFaces X p)) → ℤ) (r : ↥Q) :
    (physicalTopMatrix X Q p).mulVec x r =
      bd (extendCoeffs (physicalTopFaces X p) x) r := by
  classical
  change (∑ t : ↥(physicalTopFaces X p),
    (∑ v ∈ Finset.univ \ (r : Face m), sgn (insert v (r : Face m)) v *
      (if (t : Face m) = insert v (r : Face m) then (1 : ℤ) else 0)) * x t) = _
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  unfold bd
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.mul_sum, sum_unit_coeffs]

/-- The ambient chain statement is bijectivity of the rectangular physical matrix. -/
theorem omittedIso_iff_physical_bijective (X Q : Family m) (p : ℕ) :
    OmittedIso X Q p ↔ Function.Bijective (physicalTopMatrix X Q p).mulVec := by
  constructor
  · intro h
    constructor
    · intro x y he
      obtain ⟨u, _, unique⟩ := h (bd (extendCoeffs (physicalTopFaces X p) x))
      have hx := unique _ ⟨extend_chain X p x, fun _ _ => rfl⟩
      have hy := unique _ (show IsChain X (p + 2) (extendCoeffs (physicalTopFaces X p) y) ∧
          ∀ r ∈ Q, bd (extendCoeffs (physicalTopFaces X p) y) r =
            bd (extendCoeffs (physicalTopFaces X p) x) r from
        ⟨extend_chain X p y, fun r hr => (physical_mulVec X Q p y ⟨r, hr⟩).symm.trans
          ((congrFun he ⟨r, hr⟩).symm.trans (physical_mulVec X Q p x ⟨r, hr⟩))⟩)
      funext t
      exact (extend_mem _ x t).symm.trans
        ((congrFun (hx.trans hy.symm) t).trans (extend_mem _ y t))
    · intro y
      obtain ⟨u, ⟨hu, eq⟩, _⟩ := h (extendCoeffs Q y)
      refine ⟨fun t => u t, ?_⟩
      funext r
      rw [physical_mulVec, extend_chain_coords X p hu, eq _ r.property, extend_mem]
  · rintro ⟨inj, surj⟩ f
    obtain ⟨x, hx⟩ := surj (fun r => f r)
    refine ⟨extendCoeffs (physicalTopFaces X p) x, ⟨extend_chain X p x, ?_⟩, ?_⟩
    · intro r hr
      exact (physical_mulVec X Q p x ⟨r, hr⟩).symm.trans (congrFun hx ⟨r, hr⟩)
    · rintro u ⟨hu, eq⟩
      have hxu : (fun t : ↥(physicalTopFaces X p) => u t) = x := by
        apply inj
        funext r
        rw [physical_mulVec, extend_chain_coords X p hu, eq _ r.property]
        exact (congrFun hx r).symm
      exact (extend_chain_coords X p hu).symm.trans (congrArg (extendCoeffs _) hxu)

/-- Unique filling forces the old-facet and omitted-ridge cardinalities to agree. -/
theorem omittedIso_card_eq (X Q : Family m) (p : ℕ) (h : OmittedIso X Q p) :
    (physicalTopFaces X p).card = Q.card := by
  classical
  let A := physicalTopMatrix X Q p
  have hb : Function.Bijective A.mulVecLin := (omittedIso_iff_physical_bijective X Q p).mp h
  let e := LinearEquiv.ofBijective A.mulVecLin hb
  simpa using e.finrank_eq

def physicalTopSquare (X Q : Family m) (p : ℕ) (e : ↥(physicalTopFaces X p) ≃ ↥Q) :
    Matrix (↥(physicalTopFaces X p)) (↥(physicalTopFaces X p)) ℤ :=
  fun i j => physicalTopMatrix X Q p (e i) j

/-- Any identification of the actual finite index sets gives the same unit test. -/
theorem omittedIso_iff_unit_det (X Q : Family m) (p : ℕ)
    (e : ↥(physicalTopFaces X p) ≃ ↥Q) :
    OmittedIso X Q p ↔ IsUnit (physicalTopSquare X Q p e).det := by
  classical
  let A := physicalTopSquare X Q p e
  let reindex : ((↥Q) → ℤ) ≃ ((↥(physicalTopFaces X p)) → ℤ) :=
    { toFun := fun y i => y (e i)
      invFun := fun y r => y (e.symm r)
      left_inv := fun y => by funext r; simp
      right_inv := fun y => by funext i; simp }
  have reindexed : A.mulVec = reindex ∘ (physicalTopMatrix X Q p).mulVec := rfl
  have bij : Function.Bijective (physicalTopMatrix X Q p).mulVec ↔
      Function.Bijective A.mulVec := by
    constructor
    · intro h
      rw [reindexed]
      exact reindex.bijective.comp h
    · intro h
      have eq : reindex.symm ∘ A.mulVec = (physicalTopMatrix X Q p).mulVec := by
        funext x
        simpa only [reindexed, Function.comp_apply] using
          reindex.symm_apply_apply ((physicalTopMatrix X Q p).mulVec x)
      rw [← eq]
      exact reindex.symm.bijective.comp h
  rw [omittedIso_iff_physical_bijective, bij]
  change Function.Bijective A.mulVec ↔ IsUnit A.det
  constructor
  · intro h
    exact (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_surjective_iff_isUnit.mp h.2)
  · intro h
    have left : Function.LeftInverse (A⁻¹).mulVec A.mulVec := by
      intro x
      rw [Matrix.mulVec_mulVec, A.nonsing_inv_mul h, Matrix.one_mulVec]
    exact ⟨left.injective, Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det A).mpr h)⟩

/-- Square indexing and a unit physical determinant are jointly equivalent to unique filling. -/
theorem omittedIso_iff_exists_unit_det (X Q : Family m) (p : ℕ) :
    OmittedIso X Q p ↔ ∃ e : ↥(physicalTopFaces X p) ≃ ↥Q,
      IsUnit (physicalTopSquare X Q p e).det := by
  classical
  constructor
  · intro h
    have hc : Fintype.card (↥(physicalTopFaces X p)) = Fintype.card (↥Q) := by
      simpa using omittedIso_card_eq X Q p h
    let e := Fintype.equivOfCardEq hc
    exact ⟨e, (omittedIso_iff_unit_det X Q p e).mp h⟩
  · rintro ⟨e, hd⟩
    exact (omittedIso_iff_unit_det X Q p e).mpr hd

/-- The actual spanning integral tree criterion, expressed by a determinant
of the signed physical top boundary on exactly the omitted ridge rows. -/
theorem integral_spanning_tree_iff_physical_unit_det {p : ℕ} {X Q : Family m}
    (hX : IsComplex X) (dimX : HasDim X (p + 2)) (acX : Acyclic X)
    (hq : ∀ r ∈ Q, r ∈ X ∧ r.card = p + 2) :
    (retained X Q p ⊆ X ∧ IsComplex (retained X Q p) ∧
      HasDim (retained X Q p) (p + 1) ∧ Acyclic (retained X Q p) ∧
      ∀ r ∈ X, r.card ≤ p + 1 → r ∈ retained X Q p) ↔
      ∃ e : ↥(physicalTopFaces X p) ≃ ↥Q, IsUnit (physicalTopSquare X Q p e).det :=
  (integral_spanning_tree_iff hX dimX acX hq).trans (omittedIso_iff_exists_unit_det X Q p)

end W112.CodimTree
