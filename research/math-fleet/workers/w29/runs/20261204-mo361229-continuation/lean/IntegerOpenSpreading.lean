module

public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ProfiniteDomain.Spreading

variable (A Q : Type*) [CommRing A] [CommRing Q] [Algebra A Q]
variable [IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) Q]

/-- Nonzero integer scalars become units in the generic localization. -/
theorem integer_generic_image_isUnit (z : ℤ) (hz : z ≠ 0) :
    IsUnit (algebraMap A Q (z : A)) :=
  IsLocalization.map_units Q
    (⟨(z : A), ⟨z, mem_nonZeroDivisors_of_ne_zero hz, rfl⟩⟩ :
      Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ))

/-- The canonical map from one integer open to the generic localization,
viewed as an integer-algebra map. -/
noncomputable def integerOpenToGeneric (z : ℤ) (hz : z ≠ 0) :
    Localization.Away (z : A) →ₐ[ℤ] Q := by
  let L := Localization.Away (z : A)
  let f : L →+* Q := IsLocalization.Away.lift (S := L)
    (g := algebraMap A Q) (z : A) (integer_generic_image_isUnit A Q z hz)
  exact { f with
    commutes' := fun n => DFunLike.congr_fun
      (Subsingleton.elim (f.comp (algebraMap ℤ L)) (algebraMap ℤ Q)) n }

@[simp]
theorem integerOpenToGeneric_algebraMap (z : ℤ) (hz : z ≠ 0) (a : A) :
    integerOpenToGeneric A Q z hz (algebraMap A (Localization.Away (z : A)) a) =
      algebraMap A Q a :=
  IsLocalization.Away.lift_eq (S := Localization.Away (z : A))
    (g := algebraMap A Q) (z : A) (integer_generic_image_isUnit A Q z hz) a

/-- In a characteristic-zero domain the canonical integer-open map is injective. -/
theorem integerOpenToGeneric_injective [IsDomain A] [CharZero A]
    (z : ℤ) (hz : z ≠ 0) : Function.Injective (integerOpenToGeneric A Q z hz) := by
  let M := Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)
  have hM : M ≤ nonZeroDivisors A := by
    rintro r ⟨n, hn, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero
      (Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hn))
  have hA : Function.Injective (algebraMap A Q) := IsLocalization.injective Q hM
  let L := Localization.Away (z : A)
  have hzA : (z : A) ≠ 0 := Int.cast_ne_zero.mpr hz
  have hL : Function.Injective (algebraMap A L) :=
    IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors hzA)
  apply (IsLocalization.injective_iff_map_algebraMap_eq
    (Submonoid.powers (z : A)) (integerOpenToGeneric A Q z hz).toRingHom).mpr
  intro x y
  change algebraMap A L x = algebraMap A L y ↔
    integerOpenToGeneric A Q z hz (algebraMap A L x) =
      integerOpenToGeneric A Q z hz (algebraMap A L y)
  rw [integerOpenToGeneric_algebraMap, integerOpenToGeneric_algebraMap]
  exact hL.eq_iff.trans hA.eq_iff.symm

/-- Every finitely generated integer subalgebra of the generic localization
is contained in the image of one principal integer open. One common integer
clears all generators, and the algebraic range then contains their whole algebra. -/
theorem exists_integer_open_contains_fg_subalgebra (B : Subalgebra ℤ Q) (hB : B.FG) :
    ∃ (z : ℤ) (hz : z ≠ 0), B ≤ (integerOpenToGeneric A Q z hz).range := by
  classical
  obtain ⟨s, hs⟩ := hB
  let M := Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finset
    (R := A) (S := Q) M s
  obtain ⟨z, hz, hzc⟩ := c.property
  have hz0 : z ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hz
  have hcZ : (c : A) = (z : A) := hzc.symm
  let L := Localization.Away (z : A)
  let f := integerOpenToGeneric A Q z hz0
  have hfmap (a : A) : f (algebraMap A L a) = algebraMap A Q a :=
    integerOpenToGeneric_algebraMap A Q z hz0 a
  refine ⟨z, hz0, ?_⟩
  rw [← hs]
  apply Algebra.adjoin_le
  intro x hx
  obtain ⟨a, ha⟩ := hc x hx
  have hnum : algebraMap A Q a = algebraMap A Q (z : A) * x := by
    simpa only [Algebra.smul_def, hcZ] using ha
  let d : Submonoid.powers (z : A) := ⟨(z : A), Submonoid.mem_powers _⟩
  refine ⟨IsLocalization.mk' L a d, ?_⟩
  apply (integer_generic_image_isUnit A Q z hz0).mul_left_injective
  change f (IsLocalization.mk' L a d) * algebraMap A Q (z : A) =
    x * algebraMap A Q (z : A)
  calc
    f (IsLocalization.mk' L a d) * algebraMap A Q (z : A) =
        f (IsLocalization.mk' L a d * algebraMap A L (z : A)) := by
      rw [map_mul, hfmap]
    _ = f (algebraMap A L a) := congrArg f (IsLocalization.mk'_spec L a d)
    _ = algebraMap A Q a := hfmap a
    _ = x * algebraMap A Q (z : A) := hnum.trans (mul_comm _ _)

/-- A finitely generated integer subalgebra of the generic localization
actually embeds into one integer open, with the inclusion into the generic
ring recovered by composing with the canonical localization map. -/
theorem exists_integer_open_lift_fg_subalgebra [IsDomain A] [CharZero A]
    (B : Subalgebra ℤ Q) (hB : B.FG) :
    ∃ (z : ℤ) (hz : z ≠ 0),
      ∃ g : B →ₐ[ℤ] Localization.Away (z : A),
        Function.Injective g ∧ (integerOpenToGeneric A Q z hz).comp g = B.val := by
  obtain ⟨z, hz, hBimage⟩ := exists_integer_open_contains_fg_subalgebra A Q B hB
  let f := integerOpenToGeneric A Q z hz
  have hfi : Function.Injective f := integerOpenToGeneric_injective A Q z hz
  let e := AlgEquiv.ofInjective f hfi
  let g : B →ₐ[ℤ] Localization.Away (z : A) :=
    e.symm.toAlgHom.comp (Subalgebra.inclusion hBimage)
  refine ⟨z, hz, g, e.symm.injective.comp (Subalgebra.inclusion_injective hBimage), ?_⟩
  apply AlgHom.ext
  intro b
  change f (e.symm (Subalgebra.inclusion hBimage b)) = (b : Q)
  exact congrArg (fun v : f.range => (v : Q)) (e.apply_symm_apply _)

end ProfiniteDomain.Spreading
