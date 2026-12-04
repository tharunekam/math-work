-- Source: StacksFrontier/FieldTheory/PrimitiveHypersurfaceModel.lean
section PortModule13
section

universe u

open Polynomial

namespace Field

theorem exists_primitive_hypersurface_model (k K : Type u) [Field k] [PerfectField k] [Field K]
    [Algebra k K] [Algebra.EssFiniteType k K] {z : K} (hz : Transcendental k z) :
    ∃ (n : ℕ) (t : Fin (n + 1) → K) (y : K) (P : Polynomial (MvPolynomial (Fin (n + 1)) k)),
      AlgebraicIndependent k t ∧ P.Monic ∧
      (∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f) ∧
      eval₂ (MvPolynomial.aeval t).toRingHom y (derivative P) ≠ 0 ∧
      IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤ := by
  classical
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K
  have hne : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have : IsEmpty ((∅ : Finset K) : Set K) := by simp
    exact hz ((hs.isEmpty_iff_isAlgebraic.mp inferInstance).isAlgebraic z)
  obtain ⟨n, hn⟩ : ∃ n, s.card = n + 1 := ⟨s.card - 1, by have := hne.card_pos; lia⟩
  let e : (s : Set K) ≃ Fin (n + 1) := s.equivFin.trans (finCongr hn)
  let t : Fin (n + 1) → K := fun i => (e.symm i : K)
  have ht : AlgebraicIndependent k t := hs.1.comp e.symm e.symm.injective
  have hrange : Set.range t = (s : Set K) :=
    (e.symm.surjective.range_comp _).trans Subtype.range_coe
  set M := IntermediateField.adjoin k (Set.range t) with hM
  have : Algebra.IsSeparable M K := by rwa [hM, hrange]
  have : Algebra.EssFiniteType M K := Algebra.EssFiniteType.of_comp k M K
  have : FiniteDimensional M K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let R0 := MvPolynomial (Fin (n + 1)) k
  let tM : Fin (n + 1) → M := fun i => ⟨t i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  let : Algebra R0 M := (MvPolynomial.aeval tM).toAlgebra
  have hval : ∀ f : R0, (algebraMap R0 M f : K) = MvPolynomial.aeval t f := by
    intro f
    show (IsScalarTower.toAlgHom k M K) (MvPolynomial.aeval tM f) = _
    rw [MvPolynomial.comp_aeval_apply]
    rfl
  have hinj : Function.Injective (algebraMap R0 M) := fun a b hab =>
    ht (by rw [← hval, ← hval, hab])
  have : FaithfulSMul R0 M := (faithfulSMul_iff_algebraMap_injective R0 M).mpr hinj
  have : IsFractionRing R0 M := by
    refine IsFractionRing.of_field R0 M fun w => ?_
    obtain ⟨r, hr, q, hq, hw⟩ := IntermediateField.mem_adjoin_iff_div.mp w.2
    rw [Algebra.adjoin_range_eq_range_aeval] at hr hq
    obtain ⟨a, rfl⟩ := hr
    obtain ⟨b, rfl⟩ := hq
    refine ⟨a, b, Subtype.ext ?_⟩
    rw [hw, IntermediateField.coe_div, hval, hval]
    rfl
  obtain ⟨F, β, hFm, hFmin, hβ⟩ :=
    Field.exists_integral_primitive_element_of_isFractionRing (R := R0) (K := M) (L := K)
  let : Algebra R0 K := ((algebraMap M K).comp (algebraMap R0 M)).toAlgebra
  have : IsScalarTower R0 M K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hAeq : (MvPolynomial.aeval t).toRingHom = algebraMap R0 K :=
    RingHom.ext fun f => (hval f).symm
  have : Module.IsTorsionFree R0 K := by
    rwa [Module.isTorsionFree_iff_algebraMap_injective, ← hAeq]
  have hint : IsIntegral R0 β := ⟨F, hFm, by
    rw [← aeval_def, ← aeval_map_algebraMap M, hFmin, minpoly.aeval]⟩
  have hmin : minpoly R0 β = F := by
    apply map_injective (algebraMap R0 M) hinj
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' M hint, hFmin]
  refine ⟨n, t, β, F, ht, hFm, fun f => ?_, ?_, ?_⟩
  · rw [hAeq, ← aeval_def, ← hmin]
    exact minpoly.isIntegrallyClosed_dvd_iff hint f
  · rw [hAeq, ← aeval_def, ← aeval_map_algebraMap M, ← derivative_map, hFmin]
    exact (Algebra.IsSeparable.isSeparable M β).aeval_derivative_ne_zero (minpoly.aeval M β)
  · rw [← IntermediateField.adjoin_adjoin_left, ← hM, hβ, IntermediateField.restrictScalars_top]

theorem exists_hypersurface_localization_embedding {k K : Type u} [Field k] [Field K]
    [Algebra k K] {n : ℕ} {t : Fin (n + 1) → K} (ht : AlgebraicIndependent k t) {y : K}
    {P : Polynomial (MvPolynomial (Fin (n + 1)) k)} (hP : P.Monic)
    (hker : ∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f)
    (hgen : IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤)
    (B : Subalgebra k K) [Algebra.FiniteType k B] :

    ∃ g : MvPolynomial (Fin (n + 1)) k, MvPolynomial.aeval t g ≠ 0 ∧
      IsDomain (Polynomial (MvPolynomial (Fin (n + 1)) k) ⧸ Ideal.span {P}) ∧
      ∃ (ι : Localization.Away (Ideal.Quotient.mk (Ideal.span {P}) (C g)) →ₐ[k] K)
        (j : B →ₐ[k] Localization.Away (Ideal.Quotient.mk (Ideal.span {P}) (C g))),
        Function.Injective ι ∧ ∀ b : B, ι (j b) = (b : K) := by
  classical
  let R0 := MvPolynomial (Fin (n + 1)) k
  let : Algebra R0 K := (MvPolynomial.aeval t).toAlgebra
  have hR0 : ∀ r : R0, algebraMap R0 K r = MvPolynomial.aeval t r := fun _ => rfl
  have hker' : ∀ f : R0[X], aeval y f = 0 ↔ P ∣ f := hker
  have hyint : IsIntegral R0 y := ⟨P, hP, (hker' P).mpr dvd_rfl⟩
  let S : Subalgebra R0 K := Algebra.adjoin R0 {y}
  have hSmem : ∀ z ∈ S, ∃ f : R0[X], z = aeval y f := fun z hz => by
    obtain ⟨f, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval R0 y).le hz
    exact ⟨f, rfl⟩
  have hle : Algebra.adjoin k (Set.range t ∪ {y}) ≤ S.restrictScalars k := by
    rw [Algebra.adjoin_le_iff]
    rintro z (⟨i, rfl⟩ | rfl)
    · have : algebraMap R0 K (MvPolynomial.X i) = t i := by simp [hR0]
      rw [← this]
      exact S.algebraMap_mem _
    · exact Algebra.self_mem_adjoin_singleton R0 _
  have hden : ∀ z : K, ∃ g : R0, MvPolynomial.aeval t g ≠ 0 ∧ ∃ f : R0[X],
      MvPolynomial.aeval t g * z = aeval y f := by
    intro z
    have hz : z ∈ IntermediateField.adjoin k (Set.range t ∪ {y}) :=
      hgen ▸ IntermediateField.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    have hb' : b ∈ S := hle hb
    by_cases hb0 : b = 0
    · exact ⟨1, by simp, 0, by simp [hb0]⟩
    have hbS : (⟨b, hb'⟩ : S) ≠ 0 := fun h => hb0 (congrArg Subtype.val h)
    have hbint : IsIntegral R0 (⟨b, hb'⟩ : S) :=
      (isIntegral_algHom_iff S.val Subtype.val_injective).mp (adjoin_le_integralClosure hyint hb')
    have hcomap := Ideal.comap_ne_bot_of_integral_mem hbS (Ideal.mem_span_singleton_self _) hbint
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hcomap
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (Ideal.mem_comap.mp hr)
    have hcK : (c : K) * b = algebraMap R0 K r := congrArg Subtype.val hc
    obtain ⟨f, hf⟩ := hSmem _ (S.mul_mem c.2 (hle ha))
    refine ⟨r, fun h => hr0 (ht (by rw [h, map_zero])), f, ?_⟩
    rw [← hR0, ← hcK, ← hf]
    field_simp
  obtain ⟨SB, hSB⟩ := Algebra.FiniteType.out (R := k) (A := B)
  choose gs hgs fs hfs using fun b : B => hden b
  let g : R0 := ∏ b ∈ SB, gs b
  have hg : MvPolynomial.aeval t g ≠ 0 := by
    simp only [g, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun b _ => hgs b
  have hKden : ∀ z ∈ Algebra.adjoin k (B.val '' (SB : Set B)),
      ∃ m : ℕ, ∃ f : R0[X], MvPolynomial.aeval t g ^ m * z = aeval y f := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨b, hb, rfl⟩ := hz
      refine ⟨1, C (∏ b' ∈ SB.erase b, gs b') * fs b, ?_⟩
      rw [pow_one, map_mul, aeval_C, ← hfs, hR0, ← mul_assoc, ← map_mul,
        Finset.prod_erase_mul _ _ hb]
      rfl
    | algebraMap c =>
      refine ⟨0, C (algebraMap k R0 c), ?_⟩
      rw [pow_zero, one_mul, aeval_C, hR0, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]
    | add z w _ _ hz hw =>
      obtain ⟨m, f, hf⟩ := hz
      obtain ⟨m', f', hf'⟩ := hw
      refine ⟨m + m', C (g ^ m') * f + C (g ^ m) * f', ?_⟩
      simp only [map_add, map_mul, aeval_C, hR0, map_pow, ← hf, ← hf']
      ring
    | mul z w _ _ hz hw =>
      obtain ⟨m, f, hf⟩ := hz
      obtain ⟨m', f', hf'⟩ := hw
      refine ⟨m + m', f * f', ?_⟩
      rw [map_mul, ← hf, ← hf']
      ring
  have hBden : ∀ b : B, ∃ m : ℕ, ∃ f : R0[X], MvPolynomial.aeval t g ^ m * b = aeval y f :=
    fun b => hKden b (by rw [← AlgHom.map_adjoin, hSB]; exact ⟨b, trivial, rfl⟩)
  let I : Ideal R0[X] := Ideal.span {P}
  let q : R0[X] →ₐ[k] K := (aeval y).restrictScalars k
  have hq : ∀ f, q f = 0 ↔ f ∈ I := fun f => (hker' f).trans Ideal.mem_span_singleton.symm
  let qbar : (R0[X] ⧸ I) →ₐ[k] K := Ideal.Quotient.liftₐ I q fun f hf => (hq f).mpr hf
  have hqbar : Function.Injective qbar := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hq f).mp ha)
  let γ : R0[X] ⧸ I := Ideal.Quotient.mk I (C g)
  have hqγ : qbar γ = MvPolynomial.aeval t g := by simp [qbar, γ, q, hR0]
  let T := Localization.Away γ
  let ι : T →ₐ[k] K := IsLocalization.Away.liftAlgHom γ (f := qbar)
    (by rw [hqγ]; exact isUnit_iff_ne_zero.mpr hg)
  have hι : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers γ) a
    have hx : qbar x = 0 := by
      have h := congrArg ι (IsLocalization.mk'_spec T x s)
      rw [map_mul, ha, zero_mul] at h
      simpa [ι] using h.symm
    show IsLocalization.mk' T x s = 0
    rw [hqbar (hx.trans (map_zero qbar).symm), IsLocalization.mk'_zero]
  have hB : B ≤ ι.range := by
    intro b hb
    obtain ⟨m, f, hf⟩ := hBden ⟨b, hb⟩
    refine ⟨IsLocalization.mk' T (Ideal.Quotient.mk I f) (⟨γ ^ m, m, rfl⟩ : Submonoid.powers γ), ?_⟩
    show ι _ = b
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift,
      IsLocalization.lift_mk'_spec]
    show q f = qbar (γ ^ m) * b
    rw [map_pow, hqγ]
    exact hf.symm
  let toT : B →ₐ[k] T :=
    (AlgEquiv.ofInjective ι hι).symm.toAlgHom.comp (Subalgebra.inclusion hB)
  refine ⟨g, hg, Function.Injective.isDomain qbar hqbar, ι, toT, hι, ?_⟩
  intro b
  exact congrArg (fun z : ι.range => (z : K))
    ((AlgEquiv.ofInjective ι hι).apply_symm_apply (Subalgebra.inclusion hB b))

theorem exists_nonempty_algHom_of_hypersurface_model {k K : Type u} [Field k] [Field K]
    [Algebra k K] {n : ℕ} {t : Fin (n + 1) → K} (ht : AlgebraicIndependent k t) {y : K}
    {P : Polynomial (MvPolynomial (Fin (n + 1)) k)} (hP : P.Monic)
    (hker : ∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f)
    (hgen : IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤)
    (B : Subalgebra k K) [Algebra.FiniteType k B] :
    ∃ g : MvPolynomial (Fin (n + 1)) k, MvPolynomial.aeval t g ≠ 0 ∧
      ∀ (F : Type*) [Field F] [Algebra k F]
        (ψ : Polynomial (MvPolynomial (Fin (n + 1)) k) →ₐ[k] F),
        ψ P = 0 → ψ (C g) ≠ 0 → Nonempty (B →ₐ[k] F) := by
  obtain ⟨g, hg, _, _, toT, _, _⟩ :=
    exists_hypersurface_localization_embedding ht hP hker hgen B
  refine ⟨g, hg, fun F _ _ ψ hψP hψg => ?_⟩
  let R0 := MvPolynomial (Fin (n + 1)) k
  let I : Ideal R0[X] := Ideal.span {P}
  let γ : R0[X] ⧸ I := Ideal.Quotient.mk I (C g)
  let T := Localization.Away γ
  let ψbar : (R0[X] ⧸ I) →ₐ[k] F := Ideal.Quotient.liftₐ I ψ fun f hf => by
    obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton.mp hf
    rw [map_mul, hψP, zero_mul]
  let ψT : T →ₐ[k] F := IsLocalization.Away.liftAlgHom γ (f := ψbar)
    (by rw [show ψbar γ = ψ (C g) from rfl]; exact isUnit_iff_ne_zero.mpr hψg)
  exact ⟨ψT.comp toT⟩

/-- The actual common principal open between a finite-type algebra and its primitive
hypersurface model. The fraction-field hypothesis controls the reverse localization. -/
theorem exists_common_principal_open_of_hypersurface_model {k K : Type u}
    [Field k] [Field K] [Algebra k K] {n : ℕ} {t : Fin (n + 1) → K}
    (ht : AlgebraicIndependent k t) {y : K}
    {P : Polynomial (MvPolynomial (Fin (n + 1)) k)} (hP : P.Monic)
    (hker : ∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f)
    (hgen : IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤)
    (B : Subalgebra k K) [Algebra.FiniteType k B] [IsFractionRing B K] :
    let Q := Polynomial (MvPolynomial (Fin (n + 1)) k) ⧸ Ideal.span {P}
    IsDomain Q ∧ ∃ (a : B) (b : Q), a ≠ 0 ∧ b ≠ 0 ∧
      Nonempty (Localization.Away a ≃ₐ[k] Localization.Away b) := by
  classical
  obtain ⟨g, hg, hQ, ι, j, hι, hcomm⟩ :=
    exists_hypersurface_localization_embedding ht hP hker hgen B
  let Q := Polynomial (MvPolynomial (Fin (n + 1)) k) ⧸ Ideal.span {P}
  let γ : Q := Ideal.Quotient.mk (Ideal.span {P}) (C g)
  let T := Localization.Away γ
  letI : IsDomain Q := hQ
  letI : Algebra B T := j.toRingHom.toAlgebra
  letI : Algebra T K := ι.toRingHom.toAlgebra
  haveI : IsScalarTower k B T :=
    IsScalarTower.of_algebraMap_eq fun r => (j.commutes r).symm
  haveI : IsScalarTower B T K :=
    IsScalarTower.of_algebraMap_eq fun b => (hcomm b).symm
  haveI : Algebra.FiniteType k Q := inferInstance
  haveI : Algebra.FinitePresentation Q T := IsLocalization.Away.finitePresentation γ
  haveI : Algebra.FiniteType Q T :=
    Algebra.FiniteType.of_finitePresentation (R := Q) (A := T)
  haveI : Algebra.FiniteType k T :=
    Algebra.FiniteType.trans (R := k) (S := Q) (A := T) inferInstance inferInstance
  haveI : Algebra.FiniteType B T :=
    Algebra.FiniteType.of_restrictScalars_finiteType k B T
  obtain ⟨a, ha, hU⟩ :=
    ProfiniteDomain.PointBounds.exists_away_isLocalization_of_fraction_embedding B T K hι
  let U := Localization.Away (algebraMap B T a)
  letI : IsLocalization.Away a U := hU
  haveI : IsDomain U := IsLocalization.Away.isDomain U ha
  haveI : Algebra.IsStandardOpenImmersion Q T := ⟨γ, inferInstance⟩
  haveI : Algebra.IsStandardOpenImmersion T U := inferInstance
  haveI : Algebra.IsStandardOpenImmersion Q U :=
    Algebra.IsStandardOpenImmersion.trans Q T U
  obtain ⟨b, hb⟩ := @Algebra.IsStandardOpenImmersion.exists_away Q U
    (inferInstance : CommSemiring Q) (inferInstance : CommSemiring U)
    (inferInstance : Algebra Q U) (inferInstance : Algebra.IsStandardOpenImmersion Q U)
  letI : IsLocalization.Away b U := hb
  have hb0 : b ≠ 0 := by
    intro h
    have hunit : IsUnit (algebraMap Q U b) :=
      IsLocalization.Away.algebraMap_isUnit b
    exact hunit.ne_zero (by simp [h])
  let eB : Localization.Away a ≃ₐ[B] U :=
    IsLocalization.algEquiv (Submonoid.powers a) _ _
  let eQ : Localization.Away b ≃ₐ[Q] U :=
    IsLocalization.algEquiv (Submonoid.powers b) _ _
  exact ⟨hQ, a, b, ha, hb0,
    ⟨(eB.restrictScalars k).trans (eQ.restrictScalars k).symm⟩⟩

end Field
end
end PortModule13
