import Mathlib

/-! Genuine one-column replacements in a finite integral matrix. -/
namespace W112.SingleChamberExchange

variable {R C : Type*}

theorem cramer_image_iff [Fintype R] [DecidableEq R] (B : Matrix R R ℤ)
    (nz : B.det ≠ 0) (b : R → ℤ) :
    (∃ x, B.mulVec x=b) ↔ ∀ j, B.det ∣ (B.updateCol j b).det := by
  constructor
  · rintro ⟨x,rfl⟩ j
    rw [←Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_mulVec,
      Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
    exact ⟨x j,rfl⟩
  · intro divides
    choose x hx using divides
    have cr : B.cramer b = B.det • x := by
      funext j
      exact (B.cramer_apply b j).trans (hx j)
    have eq := B.mulVec_cramer b
    rw [cr,Matrix.mulVec_smul] at eq
    refine ⟨x,?_⟩
    funext j
    exact mul_left_cancel₀ nz (congrFun eq j)

theorem outside_column [Fintype R] [DecidableEq R] [Fintype C]
    (A : Matrix R C ℤ) (onto : Function.Surjective A.mulVec) (B : Matrix R R ℤ)
    (nonunit : ¬IsUnit B.det) : ∃ t : C, ¬∃ x, B.mulVec x=fun i => A i t := by
  classical
  by_contra none
  push_neg at none
  choose col hcol using none
  let D : Matrix R C ℤ := fun i t => col t i
  have factor : B*D=A := by
    ext i t
    exact congrFun (hcol t) i
  apply nonunit
  apply (Matrix.isUnit_iff_isUnit_det B).mp
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro y
  obtain ⟨v,hv⟩ := onto y
  refine ⟨D.mulVec v,?_⟩
  rw [Matrix.mulVec_mulVec,factor,hv]

theorem replacement_matrix [DecidableEq R] (A : Matrix R C ℤ)
    (k : R → C) (j : R) (t : C) :
    A.submatrix id (Function.update k j t) =
      (A.submatrix id k).updateCol j (fun i => A i t) := by
  ext i l
  by_cases h : l=j
  · subst l
    simp [Matrix.updateCol_apply]
  · simp [Matrix.updateCol_apply,Function.update,h]

theorem injective_of_selected_unit [Fintype R] [DecidableEq R] (A : Matrix R C ℤ)
    (f : R → C) (unit : IsUnit (A.submatrix id f).det) : Function.Injective f := by
  intro i j equal
  by_contra diff
  apply unit.ne_zero
  apply Matrix.det_zero_of_column_eq diff
  intro r
  change A r (f i) = A r (f j)
  rw [equal]

/-- The output uses the original index at every unmodified position. -/
theorem single_chamber_unit [Fintype R] [DecidableEq R] [Fintype C]
    (A : Matrix R C ℤ) (onto : Function.Surjective A.mulVec) (k : R ↪ C)
    (nonunit : ¬IsUnit (A.submatrix id k).det)
    (exchange : ∀ t : C, (¬∃ x,(A.submatrix id k).mulVec x=fun i => A i t) →
      ∃ j : R, IsUnit (((A.submatrix id k).updateCol j (fun i => A i t)).det)) :
    ∃ j : R, ∃ t : C, ∃ u : R ↪ C,
      (∀ i, u i = Function.update (k : R → C) j t i) ∧ IsUnit (A.submatrix id u).det := by
  obtain ⟨t,out⟩ := outside_column A onto (A.submatrix id k) nonunit
  obtain ⟨j,unit⟩ := exchange t out
  rw [←replacement_matrix] at unit
  let f := Function.update (k : R → C) j t
  exact ⟨j,t,⟨f,injective_of_selected_unit A f unit⟩,fun _ => rfl,unit⟩

theorem exchange_from_determinants [Fintype R] [DecidableEq R] [Fintype C]
    (A : Matrix R C ℤ) (onto : Function.Surjective A.mulVec) (k : R ↪ C)
    (nz : (A.submatrix id k).det ≠ 0) (nonunit : ¬IsUnit (A.submatrix id k).det)
    (check : ∀ t : C, (∀ j,(A.submatrix id k).det ∣
        ((A.submatrix id k).updateCol j (fun i => A i t)).det) ∨
      ∃ j : R, IsUnit (((A.submatrix id k).updateCol j (fun i => A i t)).det)) :
    ∃ u : R ↪ C, IsUnit (A.submatrix id u).det := by
  obtain ⟨_,_,u,_,unit⟩ := single_chamber_unit A onto k nonunit (fun t out =>
    (check t).resolve_left fun divides => out ((cramer_image_iff _ nz _).mpr divides))
  exact ⟨u,unit⟩

end W112.SingleChamberExchange
