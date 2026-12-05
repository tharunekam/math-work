import IntegerOpenSpreading

namespace ProfiniteDomain.Spreading

variable (A T : Type*) [CommRing A] [CommRing T] [Algebra A T]
  [IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) T]

/-- A principal integer open embeds in the common generic algebra whenever the
original model does. This allows products of fields in the generic algebra. -/
theorem integerOpen_injective_of_model_injective (hA : Function.Injective (algebraMap A T))
    (z : ℤ) (hz : z ≠ 0) : Function.Injective (integerOpenToGeneric A T z hz) := by
  let L := Localization.Away (z : A)
  let f := integerOpenToGeneric A T z hz
  apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (z : A)) f.toRingHom).mpr
  intro x y
  change algebraMap A L x = algebraMap A L y ↔ f (algebraMap A L x) = f (algebraMap A L y)
  constructor
  · exact congrArg f
  · intro h
    apply congrArg (algebraMap A L)
    apply hA
    simpa only [f, L, integerOpenToGeneric_algebraMap] using h

/-- A subalgebra containing a model and the inverse of z contains its full integer open. -/
theorem integerOpen_range_le (z : ℤ) (hz : z ≠ 0) (U : Subalgebra ℤ T)
    (hm : ∀ x : A, algebraMap A T x ∈ U) (hu : IsUnit (z : U)) :
    (integerOpenToGeneric A T z hz).range ≤ U := by
  let L := Localization.Away (z : A)
  let f : A →+* U := (algebraMap A T).codRestrict U.toSubring hm
  have hunit : IsUnit (f (z : A)) := by simpa only [map_intCast] using hu
  let g : L →+* U := IsLocalization.Away.lift (z : A) hunit
  have hg (x : A) : g (algebraMap A L x) = f x := IsLocalization.Away.lift_eq _ _ x
  have he : U.val.toRingHom.comp g = (integerOpenToGeneric A T z hz).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (z : A))
    apply RingHom.ext
    intro x
    change U.val (g (algebraMap A L x)) = integerOpenToGeneric A T z hz (algebraMap A L x)
    rw [hg, integerOpenToGeneric_algebraMap]
    rfl
  rintro _ ⟨x, rfl⟩
  exact (RingHom.congr_fun he x) ▸ (g x).property

/-- Divisors of a principal integer open's denominator are units in its image. -/
theorem integerOpen_range_unit_of_dvd {z w : ℤ} (hw : w ≠ 0) (hd : z ∣ w) :
    IsUnit (z : (integerOpenToGeneric A T w hw).range) := by
  let L := Localization.Away (w : A)
  have h : IsUnit (algebraMap A L (z : A)) :=
    IsLocalization.Away.isUnit_of_dvd (w : A) (map_dvd (Int.castRingHom A) hd)
  have hh := h.map (integerOpenToGeneric A T w hw).rangeRestrict
  simpa only [map_intCast] using hh

theorem integerOpen_range_mono {z w : ℤ} (hz : z ≠ 0) (hw : w ≠ 0) (hd : z ∣ w) :
    (integerOpenToGeneric A T z hz).range ≤ (integerOpenToGeneric A T w hw).range :=
  integerOpen_range_le A T z hz _
    (fun x => ⟨algebraMap A _ x, integerOpenToGeneric_algebraMap A T w hw x⟩)
    (integerOpen_range_unit_of_dvd A T hw hd)

/-- Two finite-type integer models of the same generic algebra, both embedded in it,
agree after inverting one nonzero integer. The conclusion identifies the entire models
on the open, including all generic components at once. -/
theorem exists_common_integer_open (B : Type*) [CommRing B] [Algebra B T]
    [IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)) T]
    [Algebra.FiniteType ℤ A] [Algebra.FiniteType ℤ B]
    (hA : Function.Injective (algebraMap A T)) (hB : Function.Injective (algebraMap B T)) :
    ∃ z : ℤ, z ≠ 0 ∧ Nonempty (Localization.Away (z : A) ≃+* Localization.Away (z : B)) := by
  let f := (algebraMap A T).toIntAlgHom
  let g := (algebraMap B T).toIntAlgHom
  have fgA : f.range.FG := by
    simpa using (Subalgebra.FG.map f (Algebra.FiniteType.out : (⊤ : Subalgebra ℤ A).FG))
  have fgB : g.range.FG := by
    simpa using (Subalgebra.FG.map g (Algebra.FiniteType.out : (⊤ : Subalgebra ℤ B).FG))
  obtain ⟨u, hu, hBu⟩ := exists_integer_open_contains_fg_subalgebra A T g.range fgB
  obtain ⟨v, hv, hAv⟩ := exists_integer_open_contains_fg_subalgebra B T f.range fgA
  let z := u * v
  have hz : z ≠ 0 := mul_ne_zero hu hv
  have huz : u ∣ z := dvd_mul_right _ _
  have hvz : v ∣ z := dvd_mul_left _ _
  let F := integerOpenToGeneric A T z hz
  let G := integerOpenToGeneric B T z hz
  have he : F.range = G.range := le_antisymm
    (integerOpen_range_le A T z hz G.range (fun a =>
      integerOpen_range_mono B T hv hz hvz (hAv ⟨a, rfl⟩))
      (integerOpen_range_unit_of_dvd B T hz dvd_rfl))
    (integerOpen_range_le B T z hz F.range (fun b =>
      integerOpen_range_mono A T hu hz huz (hBu ⟨b, rfl⟩))
      (integerOpen_range_unit_of_dvd A T hz dvd_rfl))
  let eA := AlgEquiv.ofInjective F (integerOpen_injective_of_model_injective A T hA z hz)
  let eB := AlgEquiv.ofInjective G (integerOpen_injective_of_model_injective B T hB z hz)
  exact ⟨z, hz, ⟨(eA.trans ((Subalgebra.equivOfEq _ _ he).trans eB.symm)).toRingEquiv⟩⟩

end ProfiniteDomain.Spreading
