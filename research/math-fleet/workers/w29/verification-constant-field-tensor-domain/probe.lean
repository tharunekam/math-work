import OMAStatements.S_mo_361229

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

/- Source: AxiomMath/Stacks@012108f61d7f92a6ffc35ec3f263b6da5d438125,
StacksFrontier/RingTheory/GeometricallyIrreducible/SeparableClosure/SeparableTensor.lean.
Apache-2.0. The first four declarations are extracted from the prepared Mathlib 4.33.1 port. -/

open scoped TensorProduct

theorem finite_separableClosure_kernel_aux_domain
    (k : Type*) [Field k] (ι : Type*) (k' : Type*) [Field k'] [Algebra k k'] :
    IsDomain (TensorProduct k k' (FractionRing (MvPolynomial ι k))) := by
  let P := MvPolynomial ι k
  let B := FractionRing P
  let S := TensorProduct k P k'
  have hSdom : IsDomain S := by
    have e2 : TensorProduct k k' P ≃ₐ[k'] MvPolynomial ι k' := MvPolynomial.algebraTensorAlgEquiv k
        k'
    have : IsDomain (TensorProduct k k' P) := e2.toMulEquiv.isDomain (MvPolynomial ι k')
    have e1 : TensorProduct k P k' ≃ₐ[k] TensorProduct k k' P := Algebra.TensorProduct.comm k _ _
    exact e1.toMulEquiv.isDomain (TensorProduct k k' P)
  have hinj : Function.Injective (algebraMap P S) := FaithfulSMul.algebraMap_injective P S
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid S (nonZeroDivisors P)) (TensorProduct P
      S B) :=
    IsLocalization.tensor B (nonZeroDivisors P)
  have hsub : Algebra.algebraMapSubmonoid S (nonZeroDivisors P) ≤ nonZeroDivisors S := by
    rintro x ⟨p, hp, rfl⟩
    have hp' : p ≠ 0 := by simpa [mem_nonZeroDivisors_iff_ne_zero] using hp
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact fun hh => hp' (hinj (by rw [hh]; simp))
  have hdom2 : IsDomain (TensorProduct P S B) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (TensorProduct P S B) hsub
  have ec : TensorProduct P B S ≃ₐ[B] TensorProduct k B k' :=
    Algebra.TensorProduct.cancelBaseChange k P B B k'
  have e0 : TensorProduct P S B ≃ₐ[P] TensorProduct P B S := Algebra.TensorProduct.comm P _ _
  have d1 : IsDomain (TensorProduct P B S) := e0.symm.toMulEquiv.isDomain (TensorProduct P S B)
  have d2 : IsDomain (TensorProduct k B k') := ec.symm.toMulEquiv.isDomain (TensorProduct P B S)
  have e2 : TensorProduct k B k' ≃ₐ[k] TensorProduct k k' B := Algebra.TensorProduct.comm k _ _
  exact e2.symm.toMulEquiv.isDomain (TensorProduct k B k')

theorem finite_separableClosure_kernel (k K : Type*) [Field k] [Field K] [Algebra k K]
    (s : Finset K) (htb : IsTranscendenceBasis k (fun x : (s : Set K) => (x : K)))
    (hfin : Module.Finite ↥(IntermediateField.adjoin k (s : Set K))
      ↥(separableClosure (↥(IntermediateField.adjoin k (s : Set K))) K)) :
    Module.Finite k ↥(separableClosure k K) := by
  set F₀ := IntermediateField.adjoin k (s : Set K) with hF₀def
  set k' := separableClosure k K with hk'def
  set E := separableClosure (↥F₀) K with hEdef

  have hstep1 : k' ≤ IntermediateField.restrictScalars k E :=
    separableClosure.le_restrictScalars k (↥F₀) K
  have halg : Algebra.IsAlgebraic k ↥k' := separableClosure.isAlgebraic k K

  have hld : k'.LinearDisjoint (↥F₀) := by
    have hai : AlgebraicIndependent k (fun x : (s : Set K) => (x : K)) := htb.left
    have hr : Set.range (fun x : (s : Set K) => (x : K)) = (s : Set K) := by ext y; simp
    have hadj : IntermediateField.adjoin k (Set.range (fun x : (s : Set K) => (x : K))) = F₀ := by
      rw [hF₀def, hr]
    have efield : FractionRing (MvPolynomial (s : Set K) k) ≃ₐ[k] ↥F₀ :=
      hai.aevalEquivField.trans (IntermediateField.equivOfEq hadj)
    have hdomFr : IsDomain (TensorProduct k ↥k' (FractionRing (MvPolynomial (s : Set K) k))) :=
      finite_separableClosure_kernel_aux_domain k (s : Set K) ↥k'
    have tcongr : TensorProduct k ↥k' (FractionRing (MvPolynomial (s : Set K) k)) ≃ₐ[k]
        TensorProduct k ↥k' ↥F₀ :=
      Algebra.TensorProduct.congr (AlgEquiv.refl) efield
    have hdomF₀ : IsDomain (TensorProduct k ↥k' ↥F₀) :=
      tcongr.symm.toMulEquiv.isDomain (TensorProduct k ↥k' (FractionRing (MvPolynomial (s : Set K)
          k)))
    have hisField : IsField (TensorProduct k ↥k' ↥F₀) :=
      Algebra.TensorProduct.isField_of_isAlgebraic k ↥k' ↥F₀ (Or.inl halg)
    exact IntermediateField.LinearDisjoint.of_isField hisField

  have hrank : Module.rank (↥F₀) ↥(IntermediateField.adjoin (↥F₀) (↑k' : Set K)) = Module.rank k
      ↥k' :=
    hld.adjoin_rank_eq_rank_left_of_isAlgebraic_left
  have hle : IntermediateField.adjoin (↥F₀) (↑k' : Set K) ≤ E :=
    IntermediateField.adjoin_le_iff.mpr fun _ hx => hstep1 hx
  have : Module.Finite (↥F₀) ↥E := hfin
  have hle_rank : Module.rank (↥F₀) ↥(IntermediateField.adjoin (↥F₀) (↑k' : Set K)) ≤ Module.rank
      (↥F₀) ↥E :=
    LinearMap.rank_le_of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion_injective hle)
  have hE_fin : Module.rank (↥F₀) ↥E < Cardinal.aleph0 := Module.rank_lt_aleph0_iff.mpr
      inferInstance
  have hkk'_fin : Module.rank k ↥k' < Cardinal.aleph0 := by
    rw [← hrank]
    exact hle_rank.trans_lt hE_fin
  exact Module.rank_lt_aleph0_iff.mp hkk'_fin

theorem essFiniteType_separableClosure (k K : Type*) [Field k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] :
    Algebra.EssFiniteType k (separableClosure k K) := by

  obtain ⟨s, hs⟩ :=
      IntermediateField.exists_finset_maximalFor_isTranscendenceBasis_separableClosure k K
  set F₀ := IntermediateField.adjoin k (s : Set K) with hF₀
  have htb : IsTranscendenceBasis k (fun x : (s : Set K) => (x : K)) := hs.left
  have h1 : Algebra.IsAlgebraic
      (↥(Algebra.adjoin k (Set.range (fun x : (s : Set K) => (x : K))))) K := htb.isAlgebraic
  have hr : Set.range (fun x : (s : Set K) => (x : K)) = (s : Set K) := by ext y; simp
  rw [hr] at h1
  have halg : Algebra.IsAlgebraic F₀ K := by
    constructor; intro x; rw [IntermediateField.isAlgebraic_adjoin_iff]; exact h1.isAlgebraic x
  have hEFT : Algebra.EssFiniteType F₀ K :=
    Algebra.EssFiniteType.of_comp k F₀ K
  have hfin : Module.Finite F₀ K :=
    @Algebra.finite_of_essFiniteType_of_isAlgebraic _ _ _ _ _ hEFT halg
  have hMfin : Module.Finite F₀ ↥(separableClosure F₀ K) := by
    have : FiniteDimensional F₀ K := hfin
    exact Module.Finite.of_injective
      (IsScalarTower.toAlgHom F₀ (separableClosure F₀ K) K).toLinearMap Subtype.val_injective
  have hkfin : Module.Finite k ↥(separableClosure k K) :=
    finite_separableClosure_kernel k K s htb hMfin
  infer_instance

theorem part2 (k K : Type*) [Field k] [Field K] [Algebra k K]
    (hfg : (⊤ : IntermediateField k K).FG) :
    Module.Finite k (separableClosure k K) := by

  rw [IntermediateField.fg_top_iff] at hfg

  have hef : Algebra.EssFiniteType k (separableClosure k K) :=
    essFiniteType_separableClosure k K

  exact Algebra.finite_of_essFiniteType_of_isAlgebraic


namespace ProfiniteDomain.FiniteConstants

open scoped nonZeroDivisors

/-- Over a perfect field, algebraic constants are exactly separable constants. -/
theorem algebraicClosure_eq_separableClosure
    (k K : Type*) [Field k] [PerfectField k] [Field K] [Algebra k K] :
    algebraicClosure k K = separableClosure k K := by
  ext x
  simp only [mem_algebraicClosure_iff', mem_separableClosure_iff]
  exact ⟨fun hx => PerfectField.separable_of_irreducible (minpoly.irreducible hx),
    IsSeparable.isIntegral⟩

/-- The algebraic constants of a finitely generated function field form a finite extension. -/
theorem moduleFinite_algebraicClosure
    (k K : Type*) [Field k] [PerfectField k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] : Module.Finite k (algebraicClosure k K) := by
  rw [algebraicClosure_eq_separableClosure]
  exact part2 k K (IntermediateField.fg_top k K)

/-- Over a finite base field, the constant field is finite as a type. -/
theorem finite_algebraicClosure
    (k K : Type*) [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] : Finite (algebraicClosure k K) := by
  classical
  letI := moduleFinite_algebraicClosure k K
  let b := Module.finBasis k (algebraicClosure k K)
  exact Finite.of_injective b.equivFun b.equivFun.injective

theorem algebraicClosure_card_eq_pow
    (k K : Type*) [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] :
    Nat.card (algebraicClosure k K) =
      Nat.card k ^ Module.finrank k (algebraicClosure k K) := by
  letI := moduleFinite_algebraicClosure k K
  exact Module.natCard_eq_pow_finrank

/-- No new separable constants remain after extending the base to the full constant field. -/
theorem separableClosure_over_constants_eq_bot
    (k K : Type*) [Field k] [Field K] [Algebra k K] :
    separableClosure (algebraicClosure k K) K = ⊥ := by
  apply bot_unique
  intro x hx
  rw [← algebraicClosure.algebraicClosure_eq_bot k K]
  exact (mem_separableClosure_iff.mp hx).isIntegral

/-- Constant-field finiteness for the fraction field of an actual finite-type domain. -/
theorem fractionRing_constants_finite
    (k A K : Type*) [Field k] [Finite k] [CommRing A] [IsDomain A] [Field K]
    [Algebra k A] [Algebra A K] [Algebra k K] [IsScalarTower k A K]
    [Algebra.FiniteType k A] [IsFractionRing A K] :
    Module.Finite k (algebraicClosure k K) ∧ Finite (algebraicClosure k K) := by
  letI : Algebra.EssFiniteType A K :=
    Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors A)
  letI : Algebra.EssFiniteType k K := Algebra.EssFiniteType.comp k A K
  exact ⟨moduleFinite_algebraicClosure k K, finite_algebraicClosure k K⟩

end ProfiniteDomain.FiniteConstants

#print axioms finite_separableClosure_kernel_aux_domain
#print axioms finite_separableClosure_kernel
#print axioms essFiniteType_separableClosure
#print axioms part2
#print axioms ProfiniteDomain.FiniteConstants.algebraicClosure_eq_separableClosure
#print axioms ProfiniteDomain.FiniteConstants.moduleFinite_algebraicClosure
#print axioms ProfiniteDomain.FiniteConstants.finite_algebraicClosure
#print axioms ProfiniteDomain.FiniteConstants.algebraicClosure_card_eq_pow
#print axioms ProfiniteDomain.FiniteConstants.separableClosure_over_constants_eq_bot
#print axioms ProfiniteDomain.FiniteConstants.fractionRing_constants_finite

/- Additional isolated SeparableTensor prerequisites, same pinned source and license. -/

theorem directedUnion_subdomain_isDomain
    (R : Type*) [CommRing R] [Nontrivial R]
    (S : Set (Subalgebra ℕ R))

    (hdir : DirectedOn (· ≤ ·) S)
    (hcover : ∀ x : R, ∃ A ∈ S, x ∈ A)
    (hdom : ∀ A ∈ S, IsDomain A) :
    NoZeroDivisors R := by

  refine ⟨fun {a b} hab => ?_⟩
  obtain ⟨A₁, hA₁, haA₁⟩ := hcover a
  obtain ⟨A₂, hA₂, hbA₂⟩ := hcover b
  obtain ⟨A, hA, hA₁A, hA₂A⟩ := hdir A₁ hA₁ A₂ hA₂
  have haA : a ∈ A := hA₁A haA₁
  have hbA : b ∈ A := hA₂A hbA₂
  have := hdom A hA
  set a' : ↥A := ⟨a, haA⟩ with ha'
  set b' : ↥A := ⟨b, hbA⟩ with hb'
  have hab' : a' * b' = 0 := by
    apply Subtype.ext
    push_cast
    simpa using hab
  rcases mul_eq_zero.mp hab' with h | h
  · left
    have : (a' : R) = 0 := by rw [h]; rfl
    simpa [ha'] using this
  · right
    have : (b' : R) = 0 := by rw [h]; rfl
    simpa [hb'] using this

private theorem coeff_isSeparable_of_factor
    (F K : Type*) [Field F] [Field K] [Algebra F K]
    {E : Type*} [Field E] [Algebra F E] (α : E)
    (f : Polynomial K) (hfm : f.Monic) (hfd : f ∣ (minpoly F α).map (algebraMap F K))
    (hsα : (minpoly F α).Separable) (hα0 : minpoly F α ≠ 0) (n : ℕ) :
    IsSeparable F (f.coeff n) := by
  set Ω := AlgebraicClosure K
  set fΩ := f.map (algebraMap K Ω) with hfΩ
  have hfΩmonic : fΩ.Monic := hfm.map _
  have hsplit : fΩ.Splits := IsAlgClosed.splits fΩ
  have hpΩ : (minpoly F α).map (algebraMap F Ω)
      = ((minpoly F α).map (algebraMap F K)).map (algebraMap K Ω) := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq F K Ω]
  have hpΩne : (minpoly F α).map (algebraMap F Ω) ≠ 0 := by
    rw [hpΩ]
    exact (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective K Ω)).mpr
      ((Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective F K)).mpr hα0)
  have hfΩdvd : fΩ ∣ (minpoly F α).map (algebraMap F Ω) := by
    rw [hpΩ, hfΩ]; exact Polynomial.map_dvd _ hfd
  have hroots_mem : ∀ r ∈ fΩ.roots, r ∈ Set.range (algebraMap (separableClosure F Ω) Ω) := by
    intro r hr
    have hrp : r ∈ ((minpoly F α).map (algebraMap F Ω)).roots :=
      Multiset.mem_of_le (Polynomial.roots.le_of_dvd hpΩne hfΩdvd) hr
    rw [Polynomial.mem_roots hpΩne] at hrp
    have hev : (minpoly F α).map (algebraMap F Ω) |>.IsRoot r := hrp
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def] at hev
    have hsepr : IsSeparable F r := hsα.of_dvd (minpoly.dvd F r hev)
    exact ⟨⟨r, mem_separableClosure_iff.mpr hsepr⟩, rfl⟩
  have hlift : fΩ ∈ Polynomial.lifts (algebraMap (separableClosure F Ω) Ω) := by
    rw [Polynomial.Splits.eq_prod_roots_of_monic hsplit hfΩmonic]
    apply Subsemiring.multiset_prod_mem
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨s, hs⟩ := hroots_mem r hr
    rw [Polynomial.mem_lifts]
    refine ⟨(Polynomial.X : Polynomial (separableClosure F Ω)) - Polynomial.C s, ?_⟩
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hs]
  obtain ⟨c, hc⟩ := (Polynomial.lifts_iff_coeff_lifts fΩ).mp hlift n
  have hcfΩ : fΩ.coeff n = algebraMap K Ω (f.coeff n) := by rw [hfΩ, Polynomial.coeff_map]
  have hcsep : IsSeparable F (fΩ.coeff n) := by
    rw [← hc]
    have hcs : IsSeparable F c := Algebra.IsSeparable.isSeparable F c
    have hmap : minpoly F (algebraMap (separableClosure F Ω) Ω c) = minpoly F c :=
      minpoly.algebraMap_eq (FaithfulSMul.algebraMap_injective _ _) c
    unfold IsSeparable at hcs ⊢
    rwa [hmap]
  rw [hcfΩ] at hcsep
  have hmap2 : minpoly F (algebraMap K Ω (f.coeff n)) = minpoly F (f.coeff n) :=
    minpoly.algebraMap_eq (FaithfulSMul.algebraMap_injective K Ω) (f.coeff n)
  unfold IsSeparable at hcsep ⊢
  rwa [hmap2] at hcsep

theorem tensorSep_minpoly_irreducible (F K : Type*) [Field F] [Field K] [Algebra F K]
    (hsc : separableClosure F K = ⊥)
    {E : Type*} [Field E] [Algebra F E] (α : E)
    (hα : IsIntegral F α) (hsα : (minpoly F α).Separable) :
    Irreducible ((minpoly F α).map (algebraMap F K)) := by

  set p := minpoly F α with hp
  have hpm : p.Monic := minpoly.monic hα
  have hpne : p ≠ 0 := hpm.ne_zero
  have hirr : Irreducible p := minpoly.irreducible hα
  have hpdeg : 0 < p.natDegree := hirr.natDegree_pos
  set pK := p.map (algebraMap F K) with hpK
  have hpKm : pK.Monic := hpm.map _
  have hpKdeg : pK.natDegree = p.natDegree := by rw [hpK]; exact hpm.natDegree_map _
  have hinjFK : Function.Injective (algebraMap F K) := FaithfulSMul.algebraMap_injective F K
  rw [Polynomial.Monic.irreducible_iff_natDegree hpKm]
  refine ⟨?_, ?_⟩
  · intro h1
    have : pK.natDegree = 0 := by rw [h1]; simp
    rw [hpKdeg] at this
    omega
  · intro g h hgm hhm hgh
    have hgdvd : g ∣ pK := ⟨h, hgh.symm⟩
    have hglift : g ∈ Polynomial.lifts (algebraMap F K) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      have hsep : IsSeparable F (g.coeff n) :=
        coeff_isSeparable_of_factor F K α g hgm (by rw [← hpK]; exact hgdvd)
          (by rw [← hp]; exact hsα) (by rw [← hp]; exact hpne) n
      have hmem : g.coeff n ∈ separableClosure F K := mem_separableClosure_iff.mpr hsep
      rw [hsc] at hmem
      exact IntermediateField.mem_bot.mp hmem
    obtain ⟨g₀, hg₀map, hg₀deg, hg₀mon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hglift hgm
    have hg₀dvd : g₀ ∣ p := by
      rw [← Polynomial.map_dvd_map (algebraMap F K) hinjFK hg₀mon, hg₀map, ← hpK]
      exact hgdvd
    obtain ⟨e, he⟩ := hg₀dvd
    rcases hirr.isUnit_or_isUnit he with hu | hu
    · left
      have hz : g₀.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · right
      have hez : e.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hpdeg2 : p.natDegree = g₀.natDegree + e.natDegree := by
        rw [he]; exact Polynomial.natDegree_mul (hg₀mon.ne_zero)
          (by rintro rfl; simp only [mul_zero] at he; exact hpne (by rw [he]))
      have hghdeg : pK.natDegree = g.natDegree + h.natDegree := by
        rw [← hgh]; exact hgm.natDegree_mul hhm
      omega

open Polynomial in

theorem tensorSep_finite_isField (F K : Type*) [Field F] [Field K] [Algebra F K]
    (hsc : separableClosure F K = ⊥)
    (L : IntermediateField F (SeparableClosure F)) [FiniteDimensional F L] :
    IsField (K ⊗[F] L) := by

  have hsep : Algebra.IsSeparable F L := IntermediateField.isSeparable_tower_bot F L

  set pb : PowerBasis F L := Field.powerBasisOfFiniteOfSeparable F L with hpb
  set p : F[X] := minpoly F pb.gen with hp
  set pK : K[X] := p.map (algebraMap F K) with hpK
  have hp0 : p ≠ 0 := minpoly.ne_zero (IsIntegral.of_finite F pb.gen)

  have hirr : Irreducible pK :=
    tensorSep_minpoly_irreducible F K hsc pb.gen (IsIntegral.of_finite F pb.gen)
      (Algebra.IsSeparable.isSeparable F pb.gen)
  have : Fact (Irreducible pK) := ⟨hirr⟩
  have hpKne : pK ≠ 0 := hirr.ne_zero
  have : FiniteDimensional K (AdjoinRoot pK) := (AdjoinRoot.powerBasis hpKne).finite

  have hroot : (aeval (AdjoinRoot.root pK) (minpoly F pb.gen) : AdjoinRoot pK) = 0 := by
    rw [← hp, ← Polynomial.aeval_map_algebraMap K, ← hpK, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  set g : L →ₐ[F] AdjoinRoot pK := pb.lift (AdjoinRoot.root pK) hroot with hg

  set φ := Algebra.TensorProduct.lift (Algebra.ofId K (AdjoinRoot pK)) g
    (fun x y => Commute.all _ _) with hφ
  have hφgen : φ ((1 : K) ⊗ₜ[F] pb.gen) = AdjoinRoot.root pK := by
    rw [hφ, Algebra.TensorProduct.lift_tmul]; simp [hg, PowerBasis.lift_gen]

  have hsurj : Function.Surjective φ := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← AdjoinRoot.adjoinRoot_eq_top, Algebra.adjoin_le_iff]
    rintro x rfl
    exact ⟨(1 : K) ⊗ₜ[F] pb.gen, hφgen⟩

  have hdimL : Module.finrank F L = p.natDegree := by
    rw [pb.finrank, hp, pb.natDegree_minpoly]
  have hdimT : Module.finrank K (K ⊗[F] L) = p.natDegree := by
    rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul, hdimL]
  have hdimA : Module.finrank K (AdjoinRoot pK) = p.natDegree := by
    rw [(AdjoinRoot.powerBasis hpKne).finrank, AdjoinRoot.powerBasis_dim, hpK,
      Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective F K)]
  have hdimeq : Module.finrank K (K ⊗[F] L) = Module.finrank K (AdjoinRoot pK) := by
    rw [hdimT, hdimA]
  have hinj : Function.Injective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimeq).mpr hsurj

  let e : (K ⊗[F] L) ≃ₐ[K] AdjoinRoot pK := AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩
  exact MulEquiv.isField (Field.toIsField (AdjoinRoot pK)) e.toMulEquiv

private theorem map_id_injective_of_injective (F K : Type*) [Field F] [Field K] [Algebra F K]
    {A B : Type*} [Field A] [Field B] [Algebra F A] [Algebra F B] (ι : A →ₐ[F] B)
    (hι : Function.Injective ι) :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id K K) ι) :=
  Module.Flat.lTensor_preserves_injective_linearMap (R := F) (M := K) ι.toLinearMap hι

set_option synthInstance.maxHeartbeats 40000 in

theorem geomIrred_tensor_sep_isDomain (F K : Type*) [Field F] [Field K] [Algebra F K]
    (hsc : separableClosure F K = ⊥) :
    IsDomain (K ⊗[F] (SeparableClosure F)) := by

  set R := K ⊗[F] (SeparableClosure F) with hR

  let φ : (L : IntermediateField F (SeparableClosure F)) → (K ⊗[F] L →ₐ[K] R) :=
    fun L => Algebra.TensorProduct.map (AlgHom.id K K) L.val

  have hφinj : ∀ (L : IntermediateField F (SeparableClosure F)), Function.Injective (φ L) :=
    fun L => map_id_injective_of_injective F K L.val L.val.injective

  have hmono : ∀ (L₁ L₂ : IntermediateField F (SeparableClosure F)), L₁ ≤ L₂ →
      (φ L₁).range ≤ (φ L₂).range := by
    intro L₁ L₂ h
    have hfac : φ L₁ = (φ L₂).comp
        (Algebra.TensorProduct.map (AlgHom.id K K) (IntermediateField.inclusion h)) := by
      show Algebra.TensorProduct.map (AlgHom.id K K) (L₁.val) = _
      rw [← Algebra.TensorProduct.map_comp]; congr 1
    rw [hfac, AlgHom.range_comp]
    rintro x ⟨y, -, rfl⟩
    exact ⟨_, rfl⟩

  let S : Set (Subalgebra ℕ R) :=
    { A | ∃ L : IntermediateField F (SeparableClosure F),
        FiniteDimensional F L ∧ A = ((φ L).range).restrictScalars ℕ }

  have hcov : ∀ x : R, ∃ L : IntermediateField F (SeparableClosure F),
      FiniteDimensional F L ∧ x ∈ (φ L).range := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨⊥, inferInstance, Subalgebra.zero_mem _⟩
    | tmul k s =>
        refine ⟨IntermediateField.adjoin F {s}, ?_, ?_⟩
        · exact IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral s)
        · refine ⟨k ⊗ₜ[F] ⟨s, ?_⟩, ?_⟩
          · exact IntermediateField.subset_adjoin F {s} (Set.mem_singleton s)
          · show Algebra.TensorProduct.map (AlgHom.id K K) _ _ = _
            rw [Algebra.TensorProduct.map_tmul]; rfl
    | add a b ha hb =>
        obtain ⟨L₁, hL₁, haL₁⟩ := ha
        obtain ⟨L₂, hL₂, hbL₂⟩ := hb
        refine ⟨L₁ ⊔ L₂, IntermediateField.finiteDimensional_sup L₁ L₂, ?_⟩
        exact Subalgebra.add_mem _ (hmono L₁ (L₁ ⊔ L₂) le_sup_left haL₁)
          (hmono L₂ (L₁ ⊔ L₂) le_sup_right hbL₂)

  have hnzd : NoZeroDivisors R := by
    refine directedUnion_subdomain_isDomain R S ?_ ?_ ?_
    ·
      rintro A₁ ⟨L₁, hL₁, rfl⟩ A₂ ⟨L₂, hL₂, rfl⟩
      refine ⟨((φ (L₁ ⊔ L₂)).range).restrictScalars ℕ,
        ⟨L₁ ⊔ L₂, IntermediateField.finiteDimensional_sup L₁ L₂, rfl⟩, ?_, ?_⟩
      · exact fun x hx => hmono L₁ (L₁ ⊔ L₂) le_sup_left hx
      · exact fun x hx => hmono L₂ (L₁ ⊔ L₂) le_sup_right hx
    ·
      intro x
      obtain ⟨L, hL, hxL⟩ := hcov x
      exact ⟨((φ L).range).restrictScalars ℕ, ⟨L, hL, rfl⟩, hxL⟩
    ·
      rintro A ⟨L, hL, rfl⟩
      have hfield : IsField (K ⊗[F] L) := tensorSep_finite_isField F K hsc L
      let : Field (K ⊗[F] L) := hfield.toField
      have : IsDomain (K ⊗[F] L) := Field.isDomain
      let e : (K ⊗[F] L) ≃ₐ[K] (φ L).range := AlgEquiv.ofInjective (φ L) (hφinj L)
      have : IsDomain ((φ L).range) := e.symm.toMulEquiv.isDomain (K ⊗[F] L)
      exact (inferInstance : IsDomain ((φ L).range))
  exact NoZeroDivisors.to_isDomain R

namespace ProfiniteDomain.FiniteConstants

open scoped nonZeroDivisors TensorProduct

/-- The algebraic constants over a number field are themselves a number field. -/
theorem numberField_algebraicClosure
    (k K : Type*) [Field k] [NumberField k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] : NumberField (algebraicClosure k K) := by
  letI := moduleFinite_algebraicClosure k K
  exact NumberField.of_module_finite k (algebraicClosure k K)

/-- This applies directly to the fraction field of a finite-type integer domain;
the integer domain need not already contain its algebraic constants. -/
theorem numberField_constants_of_finiteType_int
    (A K : Type*) [CommRing A] [IsDomain A] [Field K] [CharZero K]
    [Algebra A K] [IsFractionRing A K] [Algebra.FiniteType ℤ A] :
    NumberField (algebraicClosure ℚ K) := by
  letI : Algebra.EssFiniteType A K :=
    Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors A)
  letI : Algebra.EssFiniteType ℤ K := Algebra.EssFiniteType.comp ℤ A K
  letI : Algebra.EssFiniteType ℚ K := Algebra.EssFiniteType.of_comp ℤ ℚ K
  exact numberField_algebraicClosure ℚ K

/-- After adjoining all algebraic constants over a perfect base, the function field
remains a domain upon extension to the algebraic closure of those constants. -/
theorem isDomain_tensor_algebraicClosure_over_constants
    (k K : Type*) [Field k] [PerfectField k] [Field K] [Algebra k K] :
    IsDomain (K ⊗[algebraicClosure k K]
      AlgebraicClosure (algebraicClosure k K)) := by
  let E := algebraicClosure k K
  letI : PerfectField E := Algebra.IsAlgebraic.perfectField k
  letI : IsSepClosure E (AlgebraicClosure E) :=
    ⟨IsSepClosed.of_isAlgClosed (AlgebraicClosure E), inferInstance⟩
  have hsc : separableClosure E K = ⊥ := separableClosure_over_constants_eq_bot k K
  letI : IsDomain (K ⊗[E] SeparableClosure E) :=
    geomIrred_tensor_sep_isDomain E K hsc
  let e : AlgebraicClosure E ≃ₐ[E] SeparableClosure E :=
    IsSepClosure.equiv E (AlgebraicClosure E) (SeparableClosure E)
  let t : (K ⊗[E] AlgebraicClosure E) ≃ₐ[E] (K ⊗[E] SeparableClosure E) :=
    Algebra.TensorProduct.congr (AlgEquiv.refl) e
  exact t.toMulEquiv.isDomain (K ⊗[E] SeparableClosure E)

/-- The same algebraic-closure domain property descends to every algebra over the
constant field which injects into the function field. -/
theorem isDomain_tensor_algebraicClosure_of_injective_constants
    (k K : Type*) [Field k] [PerfectField k] [Field K] [Algebra k K]
    (A : Type*) [CommRing A] [Algebra (algebraicClosure k K) A]
    (ι : A →ₐ[algebraicClosure k K] K) (hι : Function.Injective ι) :
    IsDomain (A ⊗[algebraicClosure k K]
      AlgebraicClosure (algebraicClosure k K)) := by
  let E := algebraicClosure k K
  let Ω := AlgebraicClosure E
  letI : IsDomain (K ⊗[E] Ω) :=
    isDomain_tensor_algebraicClosure_over_constants k K
  let eK : (Ω ⊗[E] K) ≃ₐ[E] (K ⊗[E] Ω) := Algebra.TensorProduct.comm E Ω K
  letI : IsDomain (Ω ⊗[E] K) := eK.toMulEquiv.isDomain (K ⊗[E] Ω)
  let φ : (Ω ⊗[E] A) →ₐ[Ω] (Ω ⊗[E] K) :=
    Algebra.TensorProduct.map (AlgHom.id Ω Ω) ι
  have hφ : Function.Injective φ :=
    Module.Flat.lTensor_preserves_injective_linearMap
      (R := E) (M := Ω) ι.toLinearMap hι
  letI : IsDomain (Ω ⊗[E] A) := Function.Injective.isDomain φ.toRingHom hφ
  exact (Algebra.TensorProduct.comm E A Ω).toMulEquiv.isDomain (Ω ⊗[E] A)

end ProfiniteDomain.FiniteConstants

#print axioms directedUnion_subdomain_isDomain
#print axioms tensorSep_minpoly_irreducible
#print axioms tensorSep_finite_isField
#print axioms geomIrred_tensor_sep_isDomain
#print axioms ProfiniteDomain.FiniteConstants.numberField_algebraicClosure
#print axioms ProfiniteDomain.FiniteConstants.numberField_constants_of_finiteType_int
#print axioms ProfiniteDomain.FiniteConstants.isDomain_tensor_algebraicClosure_over_constants
#print axioms ProfiniteDomain.FiniteConstants.isDomain_tensor_algebraicClosure_of_injective_constants
