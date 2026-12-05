import ComplementGrades
import RegisteredCochainCriterion
import RelativeQuotientCriterion
import SignedFaceTranspose

/-! Integral Alexander dual acyclicity on the registered finite vertex set.
The chain and cochain maps below are the literal signed maps on simplices. -/
namespace W112.RegisteredAlexanderDual

open OMA.S_mo_364725
open W112.SignedComplement (Face)
open W112.DualRelative (Family DualBasis dualCoboundary)
open W112.SignedFaceTranspose (physicalBoundary physicalCoboundary coordinateDuality physical_adjoint_apply)
open W112.ComplementGrades (Matches coordinateEquiv)
open W112.AbsoluteGradeComplex (Faces boundary)

variable {m q l : ℕ} {X K : Family m}

/-- A complementary cochain is a functional on physical absolute chains of
the matching cardinal grade. -/
noncomputable def cochainEquiv (h : Matches X K) (d : q+l=m) :
    (DualBasis X q → ℤ) ≃ₗ[ℤ] Module.Dual ℤ (Faces K l → ℤ) :=
  (coordinateDuality (DualBasis X q)).trans (coordinateEquiv h d).symm.dualMap

/-- The relabeled signed coboundary commutes with the transpose of the
absolute physical chain boundary. -/
theorem coboundary_square (h : Matches X K) (d : q+(l+1)=m)
    (u : DualBasis X (q+1) → ℤ) :
    cochainEquiv h d (dualCoboundary X q u) =
      (boundary K l).dualMap (cochainEquiv h (show (q+1)+l=m by omega) u) := by
  let d' : (q+1)+l=m := by omega
  apply LinearMap.ext
  intro b
  change coordinateDuality _ (dualCoboundary X q u) ((coordinateEquiv h d).symm b) =
    coordinateDuality _ u ((coordinateEquiv h d').symm (boundary K l b))
  rw [physical_adjoint_apply]
  change coordinateDuality _ u (physicalBoundary X q ((coordinateEquiv h d).symm b)) =
    coordinateDuality _ u ((coordinateEquiv h d').symm (boundary K l b))
  apply congrArg (coordinateDuality _ u)
  apply (coordinateEquiv h d').injective
  rw [LinearEquiv.apply_symm_apply]
  have eq := W112.ComplementGrades.boundary_coordinateEquiv h d ((coordinateEquiv h d).symm b)
  rw [LinearEquiv.apply_symm_apply] at eq
  exact eq.symm

/-- The consecutive cochain sequences on complementary and physical indices
are isomorphic throughout the interior, including the incoming augmentation. -/
theorem exact_interior (h : Matches X K) (d : q+(l+2)=m) :
    Function.Exact (dualCoboundary X (q+1)) (dualCoboundary X q) ↔
      Function.Exact (boundary K l).dualMap (boundary K (l+1)).dualMap := by
  let d₁ : (q+2)+l=m := by omega
  let d₂ : (q+1)+(l+1)=m := by omega
  let e₁ := cochainEquiv h d₁
  let e₂ := cochainEquiv h d₂
  let e₃ := cochainEquiv h d
  change Function.Exact (physicalCoboundary X (q+1)) (physicalCoboundary X q) ↔ _
  apply LinearMap.exact_iff_of_surjective_of_bijective_of_injective _ _ _ _
    e₁.toLinearMap e₂.toLinearMap e₃.toLinearMap _ _ e₁.surjective e₂.bijective e₃.injective
  · apply LinearMap.ext
    intro u
    exact (coboundary_square h d₂ u).symm
  · apply LinearMap.ext
    intro u
    exact (coboundary_square h d u).symm

/-- At the empty-simplex endpoint exactness is injectivity of the dual
augmentation, guaranteed by an actual vertex in the matching complex. -/
theorem exact_at_empty {Y : Family m} (h : Matches X (insert ∅ Y))
    (d : q+1=m) (a : Fin m) (ha : {a}∈Y) :
    Function.Exact (dualCoboundary X (q+1)) (dualCoboundary X q) := by
  have dq : q+(0+1)=m := d
  have dz : (q+1)+0=m := by omega
  have inj := W112.RegisteredCochainCriterion.initial_dual_injective a ha
  have z₀ : dualCoboundary X q 0=0 := (physicalCoboundary X q).map_zero
  have z₁ : dualCoboundary X (q+1) 0=0 := (physicalCoboundary X (q+1)).map_zero
  intro u
  constructor
  · intro z
    have sq := coboundary_square h dq u
    rw [z,map_zero] at sq
    have zu : cochainEquiv h dz u=0 := inj (by rw [map_zero];exact sq.symm)
    have eu : u=0 := (cochainEquiv h dz).injective (by rw [map_zero];exact zu)
    exact ⟨0,z₁.trans eu.symm⟩
  · rintro ⟨v,rfl⟩
    have vz := W112.ComplementGrades.zero_above X (show m<q+2 by omega) v
    rw [vz,z₁,z₀]

/-- An acyclic registered Alexander dual gives an acyclic primal complex on
the same vertices, using the exact integral chain comparison in all grades. -/
theorem acyclic_of_matching_dual {Y : Family m} (h : Matches X (insert ∅ Y))
    (a : Fin m) (cx : IsComplex X) (vx : ∀ v : Fin m, {v}∈X)
    (cy : IsComplex Y) (ha : {a}∈Y) (ay : Acyclic Y) : Acyclic X := by
  apply (W112.RelativeQuotientCriterion.registered_acyclic_iff_dual_cochains_exact a cx vx).mpr
  intro q
  by_cases many : m≤q
  · exact W112.ComplementGrades.exact_above X many
  by_cases room : q + 2 ≤ m
  · let l := m-(q+2)
    have d : q+(l+2)=m := by dsimp [l];omega
    exact (exact_interior h d).mpr
      ((W112.RegisteredCochainCriterion.registered_acyclic_iff_dual_exact cy a ha).mp ay l)
  · exact exact_at_empty h (by omega) a ha

/-- Complementary membership of the two augmented registered families is
symmetric, including the two ground-set endpoints. -/
theorem matches_reverse {Y : Family m} (h : Matches X (insert ∅ Y)) :
    Matches Y (insert ∅ X) := by
  intro t
  constructor
  · intro present other
    have excluded := (h tᶜ).mp other
    apply excluded
    change tᶜᶜ∈insert ∅ X
    simpa only [compl_compl] using present
  · intro off
    by_contra absent
    apply off
    apply (h tᶜ).mpr
    change tᶜᶜ∉insert ∅ X
    simpa only [compl_compl] using absent

/-- Exact all-degree integral acyclicity transfer on the actual ground set. -/
theorem registered_acyclic_iff_dual {Y : Family m} (h : Matches X (insert ∅ Y))
    (a : Fin m) (cx : IsComplex X) (cy : IsComplex Y)
    (vx : ∀ v : Fin m, {v}∈X) (vy : ∀ v : Fin m, {v}∈Y) :
    Acyclic X ↔ Acyclic Y :=
  ⟨acyclic_of_matching_dual (matches_reverse h) a cy vy cx (vx a),
    acyclic_of_matching_dual h a cx vx cy (vy a)⟩

end W112.RegisteredAlexanderDual
