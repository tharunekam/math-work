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

