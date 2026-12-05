import PhysicalIncidenceMatrix

/-! Choosing actual chambers is equivalent to choosing a full signed
determinant of absolute value one. The equivalence of the two finite index
types is an ordering of the chosen columns and does not change any column. -/
namespace W112.UnimodularPhysicalSelection

open OMA.S_mo_364725 W112.DualShape
open W112.FinitePhysicalSelection W112.PhysicalIncidenceMatrix

private theorem ordered_mulVec {R C : Type*} [Fintype R] [Fintype C]
    (A : Matrix R C ℤ) (e : R ≃ C) (z : C → ℤ) :
    (A.submatrix id e).mulVec (fun i => z (e i)) = A.mulVec z := by
  classical
  funext r
  change (∑ i : R, A r (e i)*z (e i)) = ∑ c : C, A r c*z c
  exact e.sum_comp (fun c => A r c*z c)

private theorem reordering {R C : Type*} [Fintype R] [Fintype C]
    (A : Matrix R C ℤ) (e : R ≃ C) :
    Function.Bijective A.mulVec ↔ Function.Bijective (A.submatrix id e).mulVec := by
  let q : (C → ℤ) ≃ (R → ℤ) :=
    { toFun := fun f i => f (e i), invFun := fun g j => g (e.symm j),
      left_inv := by intro f; funext x; simp, right_inv := by intro g; funext i; simp }
  have commute (f : C → ℤ) : (A.submatrix id e).mulVec (q f) = A.mulVec f :=
    ordered_mulVec A e f
  constructor
  · intro h
    have eq : (A.submatrix id e).mulVec = A.mulVec ∘ q.symm := by
      funext f
      have k := commute (q.symm f)
      rw [q.apply_symm_apply] at k
      exact k
    rw [eq]
    exact h.comp q.symm.bijective
  · intro h
    have eq : A.mulVec = (A.submatrix id e).mulVec ∘ q := by
      funext f
      exact (commute f).symm
    rw [eq]
    exact h.comp q.bijective

/-- The sizes are a consequence of integral bijectivity. Row/column index
equality is unnecessary in the rectangular formulation. -/
theorem bijective_iff_unit_ordering {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R]
    (A : Matrix R C ℤ) :
    Function.Bijective A.mulVec ↔ ∃ e : R ≃ C,
      (A.submatrix id e).det = 1 ∨ (A.submatrix id e).det = -1 := by
  classical
  constructor
  · intro h
    let l : (C → ℤ) ≃ₗ[ℤ] (R → ℤ) := LinearEquiv.ofBijective A.mulVecLin h
    have size : Fintype.card R = Fintype.card C := by
      simpa only [Module.finrank_fintype_fun_eq_card] using l.finrank_eq.symm
    let e := Fintype.equivOfCardEq size
    have onto := ((reordering A e).mp h).2
    have unit : IsUnit (A.submatrix id e) := Matrix.mulVec_surjective_iff_isUnit.mp onto
    exact ⟨e,Int.isUnit_eq_one_or ((Matrix.isUnit_iff_isUnit_det _).mp unit)⟩
  · rintro ⟨e,det⟩
    let B := A.submatrix id e
    have unit : IsUnit B.det := by
      rcases det with h | h <;> change IsUnit (A.submatrix id e).det <;> rw [h] <;> simp
    have onto : Function.Surjective B.mulVec :=
      Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det B).mpr unit)
    have inj : Function.Injective B.mulVec :=
      IsNoetherian.injective_of_surjective_of_injective
        (LinearMap.id : (R → ℤ) →ₗ[ℤ] (R → ℤ)) B.mulVecLin Function.injective_id onto
    exact (reordering A e).mpr ⟨inj,onto⟩

def SelectUnitDeterminant : Prop :=
  ∀ (n m p : ℕ) (X : Family m), 0 < n → m = n+(p+1)+2 → IsComplex X → HasDim X n →
    (∀ v : Fin m, {v} ∈ X) → Acyclic X → ∀ a : Fin m,
      ∃ (T : DualCandidates X (p+1)) (e : Ridge a p ≃ Chamber (registered T.val) p),
        ((matrix a (registered T.val) p).submatrix id e).det = 1 ∨
          ((matrix a (registered T.val) p).submatrix id e).det = -1

theorem root_iff_unit_determinant :
    (type_of% @OMA.S_mo_364725.main) ↔ SelectUnitDeterminant := by
  rw [root_iff_finite_physical_basis]
  constructor
  · intro solve n m p X hn dim cx dx vx ax a
    obtain ⟨T,b⟩ := solve n m p X hn dim cx dx vx ax a
    have eq : (matrix a (registered T.val) p).mulVec = physical a (registered T.val) p :=
      funext (matrix_mulVec _ _ _)
    obtain ⟨e,h⟩ := (bijective_iff_unit_ordering _).mp (eq ▸ b)
    exact ⟨T,e,h⟩
  · intro solve n m p X hn dim cx dx vx ax a
    obtain ⟨T,e,h⟩ := solve n m p X hn dim cx dx vx ax a
    have eq : (matrix a (registered T.val) p).mulVec = physical a (registered T.val) p :=
      funext (matrix_mulVec _ _ _)
    exact ⟨T,eq ▸ (bijective_iff_unit_ordering _).mpr ⟨e,h⟩⟩

end W112.UnimodularPhysicalSelection
