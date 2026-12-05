import OMAStatements.S_mo_361229

namespace ProfiniteDomain.Spreading

/-- Closing a principal subscheme commutes with passing to an integer open. -/
noncomputable def principal_boundary_integer_open (A : Type*) [CommRing A] (a : A) (z : ℤ) :
    (Localization.Away (z : A) ⧸
      Ideal.span {algebraMap A (Localization.Away (z : A)) a}) ≃+*
      Localization.Away (z : A ⧸ Ideal.span {a}) := by
  let I : Ideal A := Ideal.span {a}
  let T := Localization.Away (z : A)
  let J : Ideal T := I.map (algebraMap A T)
  have hJ : J = Ideal.span {algebraMap A T a} := by simp [J, I, Ideal.map_span]
  let q := Ideal.quotientMap J (algebraMap A T) (Ideal.le_comap_map : I ≤ J.comap _)
  letI : Algebra (A ⧸ I) (T ⧸ J) := q.toAlgebra
  letI : IsLocalization.Away (Ideal.Quotient.mk I (z : A)) (T ⧸ J) := by
    simp only [IsLocalization.Away, ← Submonoid.map_powers]
    apply IsLocalization.of_surjective (Submonoid.powers (z : A)) T (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    · exact (Ideal.quotientMap_comp_mk _).symm
    · simp only [Ideal.mk_ker, J, le_refl]
  letI : IsLocalization.Away (z : A ⧸ I) (T ⧸ J) := by
    simpa only [map_intCast] using (inferInstance : IsLocalization.Away (Ideal.Quotient.mk I (z : A)) (T ⧸ J))
  exact (Ideal.quotEquivOfEq hJ.symm).trans
    (IsLocalization.algEquiv (Submonoid.powers (z : A ⧸ I)) (T ⧸ J) _).toRingEquiv

/-- An ordinary principal open followed by an integer open may be taken in the
opposite order. Both localize the original ring at the same element. -/
noncomputable def principal_open_integer_open (A : Type*) [CommRing A] (a : A) (z : ℤ) :
    Localization.Away (algebraMap A (Localization.Away (z : A)) a) ≃+*
      Localization.Away (z : Localization.Away a) := by
  let T := Localization.Away a
  let V := Localization.Away (z : T)
  let Z := Localization.Away (z : A)
  let U := Localization.Away (algebraMap A Z a)
  letI : IsLocalization.Away (algebraMap A T (z : A)) V := by rw [map_intCast]; infer_instance
  letI : IsLocalization.Away (a * (z : A)) V := IsLocalization.Away.mul' T V a (z : A)
  letI : IsLocalization.Away (a * (z : A)) U := IsLocalization.Away.mul Z U (z : A) a
  exact (IsLocalization.algEquiv (Submonoid.powers (a * (z : A))) U V).toRingEquiv

end ProfiniteDomain.Spreading

#print axioms ProfiniteDomain.Spreading.principal_boundary_integer_open
#print axioms ProfiniteDomain.Spreading.principal_open_integer_open
