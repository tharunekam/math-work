import FiveCommonOpenUnits
import FiveGenericOddPoints

open scoped BigOperators
namespace BealCM.FiveFibre.CommonOpen
noncomputable section

variable {R F : Type*} [CommRing R] [Field F]

/-- The common affine open inside the actual curve function field. -/
def openChart (f : R →+* F) (X Y : F) : Subring F :=
  Subring.closure (Set.range f ∪ {X, Y, Y⁻¹})

theorem constant_mem (f : R →+* F) (X Y : F) (r : R) :
    f r ∈ openChart f X Y :=
  Subring.subset_closure (Or.inl ⟨r, rfl⟩)

theorem abscissa_mem (f : R →+* F) (X Y : F) : X ∈ openChart f X Y :=
  Subring.subset_closure (Or.inr (by simp))

theorem ordinate_mem (f : R →+* F) (X Y : F) : Y ∈ openChart f X Y :=
  Subring.subset_closure (Or.inr (by simp))

theorem inverse_ordinate_mem (f : R →+* F) (X Y : F) : Y⁻¹ ∈ openChart f X Y :=
  Subring.subset_closure (Or.inr (by simp))

def coefficientMap (f : R →+* F) (X Y : F) : R →+* openChart f X Y :=
  f.codRestrict (openChart f X Y) (constant_mem f X Y)

def abscissa (f : R →+* F) (X Y : F) : openChart f X Y :=
  ⟨X, abscissa_mem f X Y⟩

def ordinateUnit (f : R →+* F) (X Y : F) (nonzero : Y ≠ 0) :
    (openChart f X Y)ˣ where
  val := ⟨Y, ordinate_mem f X Y⟩
  inv := ⟨Y⁻¹, inverse_ordinate_mem f X Y⟩
  val_inv := Subtype.ext (mul_inv_cancel₀ nonzero)
  inv_val := Subtype.ext (inv_mul_cancel₀ nonzero)

theorem inverse_unit_coe (S : Subring F) (u : Sˣ) :
    (((u⁻¹ : Sˣ) : S) : F) = ((u : S) : F)⁻¹ := by
  have nz : ((u : S) : F) ≠ 0 := (u.isUnit.map S.subtype).ne_zero
  apply mul_left_cancel₀ nz
  calc
    ((u : S) : F) * (((u⁻¹ : Sˣ) : S) : F) = 1 :=
      congrArg (fun a : S => (a : F)) u.val_inv
    _ = ((u : S) : F) * ((u : S) : F)⁻¹ := (mul_inv_cancel₀ nz).symm

/-- The branch equation constructs the actual invertible wild denominator
in the common open ring. -/
theorem branch_pole_unit {ι : Type*} [Fintype ι]
    (f : R →+* F) (X Y : F) (nonzero : Y ≠ 0)
    (roots : ι → R) (curve : Y ^ 2 = ∏ j : ι, (X - f (roots j)))
    (L : R) (d : Rˣ) (j : ι) (pole : (d : R) * roots j = L) :
    ∃ D : (openChart f X Y)ˣ,
      ((D : openChart f X Y) : F) = f L - f (d : R) * X := by
  let S := openChart f X Y
  let c := coefficientMap f X Y
  let x := abscissa f X Y
  let yu := ordinateUnit f X Y nonzero
  have equation : (yu : S) ^ 2 = ∏ i : ι, (x - c (roots i)) := by
    apply Subtype.ext
    simpa [yu, ordinateUnit, x, abscissa, c, coefficientMap] using curve
  have factor : c (d : R) * c (roots j) = c L := by rw [← map_mul, pole]
  obtain ⟨D, hD⟩ := wild_pole_unit x (yu : S) (c L) (c (d : R))
    (fun i => c (roots i)) j equation yu.isUnit (d.isUnit.map c) factor
  exact ⟨D, congrArg (fun a : S => (a : F)) hD⟩

/-- The explicit rational coordinate formulas preserve the actual common
open. Finite order supplies the inverse map on the same ring. -/
theorem rational_action (f : R →+* F) (X Y : F) (nonzero : Y ≠ 0)
    (σ : R ≃+* R) (ρ : F ≃+* F)
    (coefficients : ∀ r, ρ (f r) = f (σ r))
    (A C : Rˣ) (D : (openChart f X Y)ˣ)
    (xaction : ρ X = f (A : R) * X / ((D : openChart f X Y) : F))
    (yaction : ρ Y = f (C : R) * Y / ((D : openChart f X Y) : F) ^ 3)
    (n : ℕ) (positive : 0 < n) (finite_order : ρ ^ n = 1) :
    ∃ action : openChart f X Y ≃+* openChart f X Y,
      ∀ z, ((action z : openChart f X Y) : F) = ρ z := by
  let S := openChart f X Y
  let c := coefficientMap f X Y
  let x := abscissa f X Y
  let yu := ordinateUnit f X Y nonzero
  let au : Sˣ := Units.map c A
  let cu : Sˣ := Units.map c C
  let movedX : S := (au : S) * x * (D⁻¹ : Sˣ)
  let movedY : Sˣ := cu * yu * D⁻¹ ^ 3
  have hx : (movedX : F) = ρ X := by
    rw [xaction]
    change f (A : R) * X * (((D⁻¹ : Sˣ) : S) : F) = _
    rw [inverse_unit_coe, div_eq_mul_inv]
  have hy : ((movedY : S) : F) = ρ Y := by
    rw [yaction]
    change f (C : R) * Y * (((D⁻¹ : Sˣ) : S) : F) ^ 3 = _
    rw [inverse_unit_coe]
    simp only [div_eq_mul_inv, inv_pow]
  have hi : (((movedY⁻¹ : Sˣ) : S) : F) = ρ (Y⁻¹) := by
    rw [inverse_unit_coe, hy, map_inv₀]
  have stable : ∀ z ∈ S, ρ z ∈ S := by
    change S ≤ S.comap ρ.toRingHom
    apply Subring.closure_le.mpr
    intro z hz
    change ρ z ∈ S
    rcases hz with h | h
    · obtain ⟨r, rfl⟩ := h
      rw [coefficients]
      exact constant_mem f X Y (σ r)
    · have coordinate_cases : z = X ∨ z = Y ∨ z = Y⁻¹ := by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h
      rcases coordinate_cases with rfl | rfl | rfl
      · rw [← hx]
        exact movedX.property
      · rw [← hy]
        exact (movedY : S).property
      · rw [← hi]
        exact (movedY⁻¹ : Sˣ).val.property
  have iteration (m : ℕ) (z : F) : (ρ^[m]) z = (ρ ^ m) z := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ']
      rfl
  have iterate_identity (z : F) : (ρ^[n]) z = z := by
    rw [iteration, finite_order]
    rfl
  exact ⟨restrictAction S ρ stable n positive iterate_identity, fun _ => rfl⟩

#print axioms branch_pole_unit
#print axioms rational_action
end
end BealCM.FiveFibre.CommonOpen
