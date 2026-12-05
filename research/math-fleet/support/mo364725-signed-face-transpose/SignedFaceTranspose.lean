import SignedFaceIncidence
import DualRelative

/-! The transpose of the literal physical boundary on two successive
complement-cardinality layers, in finite integer coordinate modules. -/
namespace W112.SignedFaceTranspose

open OMA.S_mo_364725 W112.SignedComplement W112.DualRelative
open W112.SignedFaceIncidence

variable {m : ℕ}

private theorem extend_add (K : Family m) (q : ℕ) (u v : DualBasis K q → ℤ) (s : Face m) :
    extendDual K q (u+v) s=extendDual K q u s + extendDual K q v s := by
  by_cases h : sᶜ.card=q ∧ sᶜ∉augmented K <;> simp [extendDual,h]

private theorem extend_smul (K : Family m) (q : ℕ) (a : ℤ) (u : DualBasis K q → ℤ) (s : Face m) :
    extendDual K q (a • u) s=a*extendDual K q u s := by
  by_cases h : sᶜ.card=q ∧ sᶜ∉augmented K <;> simp [extendDual,h]

/-- The physical differential drops one vertex of the actual dual simplex. -/
def physicalBoundary (K : Family m) (q : ℕ) :
    (DualBasis K q → ℤ) →ₗ[ℤ] (DualBasis K (q+1) → ℤ) where
  toFun c s := bd (extendDual K q c) s.val
  map_add' c d := by
    funext s
    simp only [bd,extend_add,mul_add,Finset.sum_add_distrib,Pi.add_apply]
  map_smul' k c := by
    funext s
    change (∑ v ∈ Finset.univ \ s.val,sgn (insert v s.val) v * extendDual K q (k • c) (insert v s.val)) =
      k * ∑ v ∈ Finset.univ \ s.val,sgn (insert v s.val) v * extendDual K q c (insert v s.val)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [extend_smul]
    ring

/-- The signed dual coboundary from the relative-chain module, as a linear map. -/
def physicalCoboundary (K : Family m) (q : ℕ) :
    (DualBasis K (q+1) → ℤ) →ₗ[ℤ] (DualBasis K q → ℤ) where
  toFun c := dualCoboundary K q c
  map_add' c d := by
    funext t
    simp only [dualCoboundary,cobd,extend_add,mul_add,Finset.sum_add_distrib,Pi.add_apply]
  map_smul' k c := by
    funext t
    change (∑ v ∈ t.val,sgn t.val v * extendDual K (q+1) (k • c) (t.val.erase v)) =
      k * ∑ v ∈ t.val,sgn t.val v * extendDual K (q+1) c (t.val.erase v)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [extend_smul]
    ring

theorem physicalBoundary_apply (K : Family m) (q : ℕ) (c : DualBasis K q → ℤ)
    (s : DualBasis K (q+1)) : physicalBoundary K q c s=bd (extendDual K q c) s.val := rfl

theorem physicalCoboundary_apply (K : Family m) (q : ℕ) (c : DualBasis K (q+1) → ℤ) :
    physicalCoboundary K q c=dualCoboundary K q c := rfl

/-- Zero extension takes a standard finite coordinate vector to the
literal delta function on all simplices. -/
theorem extend_basis (K : Family m) (q : ℕ) (u : DualBasis K q) :
    extendDual K q (Pi.basisFun ℤ (DualBasis K q) u) = delta u.val := by
  classical
  funext t
  by_cases eq : u.val=t
  · rw [←eq]
    simp [extendDual,u.property,Pi.basisFun_apply,delta]
  · by_cases h : tᶜ.card=q ∧ tᶜ∉augmented K
    · have ne : (⟨t,h⟩ : DualBasis K q) ≠ u := fun same => eq (congrArg Subtype.val same.symm)
      simp [extendDual,h,Pi.basisFun_apply,Pi.single_eq_of_ne ne,delta,eq]
    · simp [extendDual,h,delta,eq]

/-- An entrywise transpose statement on the physical restricted matrices. -/
theorem incidence_transpose (K : Family m) (q : ℕ)
    (s : DualBasis K (q+1)) (t : DualBasis K q) :
    physicalBoundary K q (Pi.basisFun ℤ _ t) s =
      physicalCoboundary K q (Pi.basisFun ℤ _ s) t := by
  change bd (extendDual K q (Pi.basisFun ℤ _ t)) s.val =
    cobd (extendDual K (q+1) (Pi.basisFun ℤ _ s)) t.val
  rw [extend_basis,extend_basis]
  exact boundary_delta_transpose s.val t.val

/-- The standard integral self-duality of a finite simplex coordinate module. -/
noncomputable def coordinateDuality (I : Type*) [Fintype I] [DecidableEq I] :
    (I → ℤ) ≃ₗ[ℤ] Module.Dual ℤ (I → ℤ) := (Pi.basisFun ℤ I).toDualEquiv

private theorem pairing_right {I : Type*} [Fintype I] [DecidableEq I] (v : I → ℤ) (i : I) :
    coordinateDuality I v (Pi.basisFun ℤ I i)=v i := by
  change (Pi.basisFun ℤ I).toDual v (Pi.basisFun ℤ I i)=v i
  rw [Module.Basis.toDual_apply_left,Pi.basisFun_repr]

private theorem pairing_left {I : Type*} [Fintype I] [DecidableEq I] (i : I) (v : I → ℤ) :
    coordinateDuality I (Pi.basisFun ℤ I i) v=v i := by
  change (Pi.basisFun ℤ I).toDual (Pi.basisFun ℤ I i) v=v i
  rw [Module.Basis.toDual_apply_right,Pi.basisFun_repr]

/-- Under coordinate evaluation the registered coboundary is exactly the
linear transpose of the registered physical boundary, uniformly in q. -/
theorem physical_adjoint (K : Family m) (q : ℕ) :
    (coordinateDuality (DualBasis K q)).toLinearMap.comp (physicalCoboundary K q) =
      (physicalBoundary K q).dualMap.comp (coordinateDuality (DualBasis K (q+1))).toLinearMap := by
  apply (Pi.basisFun ℤ (DualBasis K (q+1))).ext
  intro s
  apply (Pi.basisFun ℤ (DualBasis K q)).ext
  intro t
  change coordinateDuality _ (physicalCoboundary K q (Pi.basisFun ℤ _ s)) (Pi.basisFun ℤ _ t) =
    coordinateDuality _ (Pi.basisFun ℤ _ s) (physicalBoundary K q (Pi.basisFun ℤ _ t))
  rw [pairing_right,pairing_left]
  exact (incidence_transpose K q s t).symm

/-- Evaluation on an arbitrary cochain, for subsequent exactness transfer. -/
theorem physical_adjoint_apply (K : Family m) (q : ℕ) (u : DualBasis K (q+1) → ℤ) :
    coordinateDuality _ (dualCoboundary K q u) =
      (physicalBoundary K q).dualMap (coordinateDuality _ u) :=
  DFunLike.congr_fun (physical_adjoint K q) u

end W112.SignedFaceTranspose
