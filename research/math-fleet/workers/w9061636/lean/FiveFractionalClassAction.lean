import FiveClassMapFunctor

open scoped nonZeroDivisors

namespace BealCM.FiveFibre
noncomputable section

/-- Semilinear transport sends an integral ideal to its ordinary ring-map image. -/
theorem fractionalAction_coeIdeal {R S K L : Type*}
    [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [CommRing K] [CommRing L] [Algebra R K] [Algebra S L]
    [IsFractionRing R K] [IsFractionRing S L]
    (e : R ≃+* S) (I : Ideal R) :
    FractionalIdeal.ringEquivOfRingEquiv K L e (I : FractionalIdeal R⁰ K) =
      (I.map e.toRingHom : FractionalIdeal S⁰ L) := by
  letI : RingHomInvPair (e : R →+* S) e.symm := RingHomInvPair.of_ringEquiv e
  ext x
  change x ∈ Submodule.map
    (IsFractionRing.semilinearEquivOfRingEquiv K L e).toLinearMap
    (I : FractionalIdeal R⁰ K).val ↔
      x ∈ (I.map e.toRingHom : FractionalIdeal S⁰ L)
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨r, hr, rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hy
    exact (FractionalIdeal.mem_coeIdeal S⁰).mpr
      ⟨e r, Ideal.mem_map_of_mem e.toRingHom hr,
        (IsFractionRing.semilinearEquivOfRingEquiv_algebraMap K L e r).symm⟩
  · intro hx
    obtain ⟨s, hs, rfl⟩ := (FractionalIdeal.mem_coeIdeal S⁰).mp hx
    obtain ⟨r, hr, rfl⟩ :=
      (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hs
    exact ⟨algebraMap R K r,
      (FractionalIdeal.mem_coeIdeal R⁰).mpr ⟨r, hr, rfl⟩,
      IsFractionRing.semilinearEquivOfRingEquiv_algebraMap K L e r⟩

/-- The existing class-group action agrees with the fractional-ideal quotient action
for any chosen fraction fields. -/
theorem classEquiv_fractional_quotient {R S K L : Type*}
    [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
    [Field K] [Field L] [Algebra R K] [Algebra S L]
    [IsFractionRing R K] [IsFractionRing S L]
    (e : R ≃+* S) (D : ClassGroup R) :
    ClassGroup.equiv L (classEquiv e D) =
      QuotientGroup.congr
        (toPrincipalIdeal R K).range (toPrincipalIdeal S L).range
        (Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv K L e))
        (FractionalIdeal.map_ringEquivOfRingEquiv_toPrincipalIdeal
          (K := K) (L := L) e)
        (ClassGroup.equiv K D) := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective D
  change ClassGroup.equiv L
    (classMap e.toRingHom e.injective (ClassGroup.mk0 I)) = _
  rw [classMap_integral, ClassGroup.equiv_mk0, ClassGroup.equiv_mk0,
    QuotientGroup.congr_mk']
  congr 1
  apply Units.ext
  change (I.val.map e.toRingHom : FractionalIdeal S⁰ L) =
    FractionalIdeal.ringEquivOfRingEquiv K L e (I.val : FractionalIdeal R⁰ K)
  exact (fractionalAction_coeIdeal e I.val).symm

/-- Transporting a unit fractional ideal and then taking its class agrees with
the existing class-group action. -/
theorem classEquiv_mk_fractional {R S K L : Type*}
    [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
    [Field K] [Field L] [Algebra R K] [Algebra S L]
    [IsFractionRing R K] [IsFractionRing S L]
    (e : R ≃+* S) (I : (FractionalIdeal R⁰ K)ˣ) :
    classEquiv e (ClassGroup.mk K I) =
      ClassGroup.mk L
        (Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv K L e) I) := by
  apply (ClassGroup.equiv L).injective
  rw [classEquiv_fractional_quotient (K := K) (L := L),
    ClassGroup.equiv_mk, ClassGroup.equiv_mk, QuotientGroup.congr_mk']
  congr 1
  simp [← Units.val_inj]

/-- The existing class-group functor equals Mathlib's isomorphism-induced action. -/
theorem classEquiv_eq_mulEquiv {R S : Type*}
    [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
    (e : R ≃+* S) :
    classEquiv e = ClassGroup.mulEquiv e := by
  apply MulEquiv.ext
  intro D
  apply (ClassGroup.equiv (FractionRing S)).injective
  rw [classEquiv_fractional_quotient (K := FractionRing R) (L := FractionRing S)]
  simp only [ClassGroup.mulEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]

/-- The representative formula for the pinned Mathlib class-group equivalence. -/
theorem classGroup_mulEquiv_mk0 {R S : Type*}
    [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
    (e : R ≃+* S) (I : (Ideal R)⁰) :
    ClassGroup.mulEquiv e (ClassGroup.mk0 I) =
      ClassGroup.mk0 ⟨I.val.map e.toRingHom,
        mem_nonZeroDivisors_iff_ne_zero.mpr
          ((Ideal.map_eq_bot_iff_of_injective e.injective).not.mpr
            (mem_nonZeroDivisors_iff_ne_zero.mp I.property))⟩ := by
  rw [← classEquiv_eq_mulEquiv]
  exact classMap_integral e.toRingHom e.injective I

#print axioms fractionalAction_coeIdeal
#print axioms classEquiv_fractional_quotient
#print axioms classEquiv_mk_fractional
#print axioms classEquiv_eq_mulEquiv
#print axioms classGroup_mulEquiv_mk0

end BealCM.FiveFibre
