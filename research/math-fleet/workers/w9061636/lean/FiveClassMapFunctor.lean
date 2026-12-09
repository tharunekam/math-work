import FiveClassMapBase

open scoped BigOperators nonZeroDivisors

namespace BealCM.FiveFibre
noncomputable section

/-- Ideal-class extension along a specified injective ring homomorphism. -/
def classMap {R S : Type*} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    (f : R →+* S) (injective : Function.Injective f) :
    ClassGroup R →* ClassGroup S :=
  letI : Algebra R S := f.toAlgebra
  letI : Module.IsTorsionFree R S :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr injective
  ClassGroup.extendedHom R S

theorem classMap_integral {R S : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S]
    (f : R →+* S) (injective : Function.Injective f) (I : (Ideal R)⁰) :
    classMap f injective (ClassGroup.mk0 I) =
      ClassGroup.mk0 ⟨I.val.map f, mem_nonZeroDivisors_iff_ne_zero.mpr
        ((Ideal.map_eq_bot_iff_of_injective injective).not.mpr
          (mem_nonZeroDivisors_iff_ne_zero.mp I.property))⟩ := by
  let : Algebra R S := f.toAlgebra
  have : Module.IsTorsionFree R S :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr injective
  exact ClassGroup.extendedHom_mk0 R S I

theorem classMap_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [IsDedekindDomain R] [IsDedekindDomain S] [IsDedekindDomain T]
    (f : R →+* S) (g : S →+* T)
    (hf : Function.Injective f) (hg : Function.Injective g) (D : ClassGroup R) :
    classMap g hg (classMap f hf D) =
      classMap (g.comp f) (hg.comp hf) D := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective D
  rw [classMap_integral, classMap_integral, classMap_integral]
  congr 1
  apply Subtype.ext
  simp only [Ideal.map_map]

theorem classMap_identity {R : Type*} [CommRing R] [IsDedekindDomain R]
    (D : ClassGroup R) :
    classMap (RingHom.id R) Function.injective_id D = D := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective D
  rw [classMap_integral]
  congr 1
  apply Subtype.ext
  simp only [Ideal.map_id]

/-- A ring isomorphism induces an isomorphism of the actual ideal class groups. -/
def classEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S] (e : R ≃+* S) :
    ClassGroup R ≃* ClassGroup S where
  toFun := classMap e.toRingHom e.injective
  invFun := classMap e.symm.toRingHom e.symm.injective
  left_inv D := by
    have composition := classMap_comp e.toRingHom e.symm.toRingHom
      (show Function.Injective e.toRingHom from e.injective)
      (show Function.Injective e.symm.toRingHom from e.symm.injective) D
    have identity : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := by
      apply RingHom.ext
      intro z
      exact e.symm_apply_apply z
    exact composition.trans (by simpa only [identity] using classMap_identity D)
  right_inv D := by
    have composition := classMap_comp e.symm.toRingHom e.toRingHom
      (show Function.Injective e.symm.toRingHom from e.symm.injective)
      (show Function.Injective e.toRingHom from e.injective) D
    have identity : e.toRingHom.comp e.symm.toRingHom = RingHom.id S := by
      apply RingHom.ext
      intro z
      exact e.apply_symm_apply z
    exact composition.trans (by simpa only [identity] using classMap_identity D)
  map_mul' := (classMap e.toRingHom e.injective).map_mul

theorem classEquiv_apply {R : Type*} [CommRing R] [IsDedekindDomain R]
    (e : R ≃+* R) (D : ClassGroup R) :
    classEquiv e D = classEnd e.toRingHom e.injective D := rfl

theorem classEquiv_mul {R : Type*} [CommRing R] [IsDedekindDomain R]
    (e f : R ≃+* R) (D : ClassGroup R) :
    classEquiv (e * f) D = classEquiv e (classEquiv f D) := by
  exact (classMap_comp f.toRingHom e.toRingHom f.injective e.injective D).symm

theorem classEquiv_identity {R : Type*} [CommRing R] [IsDedekindDomain R]
    (D : ClassGroup R) :
    classEquiv (1 : R ≃+* R) D = D :=
  classMap_identity D

/-- A commuting square of injective ring maps induces a commuting class-group square. -/
theorem classMap_intertwines {R S : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S]
    (f : R →+* S) (hf : Function.Injective f)
    (sourceAction : R →+* R) (sourceInjective : Function.Injective sourceAction)
    (targetAction : S →+* S) (targetInjective : Function.Injective targetAction)
    (compatible : targetAction.comp f = f.comp sourceAction) (D : ClassGroup R) :
    classEnd targetAction targetInjective (classMap f hf D) =
      classMap f hf (classEnd sourceAction sourceInjective D) := by
  change classMap targetAction targetInjective (classMap f hf D) =
    classMap f hf (classMap sourceAction sourceInjective D)
  simp only [classMap_comp, compatible]

/-- A finite norm identity descends along a surjective map of actual class groups. -/
theorem class_norm_descends {R S ι : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S] [Fintype ι]
    (f : R →+* S) (hf : Function.Injective f)
    (surjective : Function.Surjective (classMap f hf))
    (sourceActions : ι → R →+* R) (sourceInjective : ∀ j, Function.Injective (sourceActions j))
    (targetActions : ι → S →+* S) (targetInjective : ∀ j, Function.Injective (targetActions j))
    (compatible : ∀ j, (targetActions j).comp f = f.comp (sourceActions j))
    (norm : ∀ D : ClassGroup R, (∏ j, classEnd (sourceActions j) (sourceInjective j) D) = 1)
    (D : ClassGroup S) :
    (∏ j, classEnd (targetActions j) (targetInjective j) D) = 1 := by
  obtain ⟨C, rfl⟩ := surjective D
  have commute (j : ι) :
      classEnd (targetActions j) (targetInjective j) (classMap f hf C) =
        classMap f hf (classEnd (sourceActions j) (sourceInjective j) C) := by
    exact classMap_intertwines f hf (sourceActions j) (sourceInjective j)
      (targetActions j) (targetInjective j) (compatible j) C
  simp_rw [commute]
  rw [← map_prod, norm, map_one]

/-- Conjugating every actual ring action transports its finite class-group norm. -/
theorem class_norm_conjugates {R ι : Type*} [CommRing R] [IsDedekindDomain R]
    [Fintype ι] (changeChart : R ≃+* R) (actions : ι → R ≃+* R)
    (norm : ∀ D : ClassGroup R, (∏ j, classEquiv (actions j) D) = 1)
    (D : ClassGroup R) :
    (∏ j, classEquiv (changeChart * actions j * changeChart⁻¹) D) = 1 := by
  simp_rw [classEquiv_mul]
  rw [← map_prod, norm, map_one]

#print axioms classMap_integral
#print axioms classMap_comp
#print axioms classMap_identity
#print axioms classEquiv_apply
#print axioms classEquiv_mul
#print axioms classEquiv_identity
#print axioms classMap_intertwines
#print axioms class_norm_descends
#print axioms class_norm_conjugates

end
end BealCM.FiveFibre
