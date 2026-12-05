import ArithmeticCurves

namespace ProfiniteDomain.FiniteProductMass

open OMA.S_mo_361229 NumberField ProfiniteDomain.Spreading

private theorem integer_type_localized {A : Type} [CommRing A] {a b : Algebra ℤ A}
    (h : @Algebra.FiniteType ℤ A _ _ a) : @Algebra.FiniteType ℤ A _ _ b :=
  (Subsingleton.elim a b) ▸ h

/-- If a finite-type integer algebra embeds in a number field, every finite-type
integer algebra with isomorphic profinite completion also embeds in a number field. -/
theorem number_field_embedding_transfers {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
    (K : Type) [Field K] [NumberField K] (ι : R →+* K) (hι : Function.Injective ι)
    (e : profCompl R ≃+* profCompl S) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : S →+* L), Function.Injective j := by
  letI : IsDomain R := hι.isDomain ι
  letI : IsDomain S := domain_of_number_field_embedding K ι hι e
  let f : FractionRing R →+* K := IsFractionRing.lift hι
  letI : NumberField (FractionRing R) := NumberField.of_ringEquiv _ _ f.rangeRestrictFieldEquiv.symm
  letI : CharZero R := ⟨fun m n he => Nat.cast_injective (R := K)
    (by simpa only [map_natCast] using congrArg ι he)⟩
  letI : CharZero S := ⟨fun m n h => by
    apply Nat.cast_injective (R := R)
    simpa only [Int.cast_natCast] using ((Reducedness.intCast_eq_iff e (m : ℤ) (n : ℤ)).mpr
      (by simpa only [Int.cast_natCast] using h))⟩
  obtain ⟨z, hz, ⟨eR⟩⟩ := exists_numberRing_integer_open R (FractionRing R)
  let O := RingOfIntegers (FractionRing R)
  let OZ := Localization.Away (z : O)
  let RZ := Localization.Away (z : R)
  let SZ := Localization.Away (z : S)
  have hO : (z : O) ≠ 0 := Int.cast_ne_zero.mpr hz
  letI : IsDomain OZ := IsLocalization.isDomain_of_le_nonZeroDivisors OZ
    (powers_le_nonZeroDivisors_of_noZeroDivisors hO)
  letI : IsDedekindDomain OZ := IsLocalization.isDedekindDomain O
    (powers_le_nonZeroDivisors_of_noZeroDivisors hO) OZ
  letI : Ring.KrullDimLE 1 RZ := Ring.krullDimLE_iff.mpr <| by
    rw [ringKrullDim_eq_of_ringEquiv eR]
    exact Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 1 OZ)
  letI : Ring.KrullDimLE 1 SZ := localized_target_dimension_le_one e z
  have hn : (z : S) ≠ 0 := Int.cast_ne_zero.mpr hz
  have hm := powers_le_nonZeroDivisors_of_noZeroDivisors hn
  letI : IsDomain SZ := IsLocalization.isDomain_of_le_nonZeroDivisors SZ hm
  have hi : Function.Injective (algebraMap S SZ) := IsLocalization.injective SZ hm
  letI : CharZero SZ := charZero_of_injective_ringHom hi
  have hft : Algebra.FiniteType ℤ SZ := Algebra.FiniteType.trans (S := S) inferInstance inferInstance
  letI : NumberField (FractionRing SZ) :=
    @fraction_numberField_of_dimension_one SZ _ _ _ (integer_type_localized hft) _
  let g := (algebraMap SZ (FractionRing SZ)).comp (algebraMap S SZ)
  exact ⟨FractionRing SZ, inferInstance, inferInstance, g,
    (IsFractionRing.injective SZ (FractionRing SZ)).comp hi⟩

end ProfiniteDomain.FiniteProductMass
