import OMAStatements.S_mo_361229

namespace ProfiniteDomain.PointBounds

open scoped TensorProduct nonZeroDivisors

/-- Geometric integrality passes from an affine algebra to its fraction field by
localizing its geometrically integral base change at nonzero divisors. -/
theorem fraction_tensor_domain (k B Ω : Type) [Field k] [CommRing B] [IsDomain B]
    [Algebra k B] [Field Ω] [Algebra k Ω] [IsDomain (B ⊗[k] Ω)] :
    IsDomain ((FractionRing B) ⊗[k] Ω) := by
  let T := B ⊗[k] Ω
  let K := FractionRing B
  have hinj : Function.Injective (algebraMap B T) :=
    Algebra.TensorProduct.includeLeft_injective (S := k) (algebraMap k Ω).injective
  have hsub : Algebra.algebraMapSubmonoid T (nonZeroDivisors B) ≤ nonZeroDivisors T := by
    rintro x ⟨b, hb, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (fun h => nonZeroDivisors.ne_zero hb (hinj (h.trans (map_zero _).symm)))
  letI : IsLocalization (Algebra.algebraMapSubmonoid T (nonZeroDivisors B)) (T ⊗[B] K) :=
    IsLocalization.tensor K (nonZeroDivisors B)
  letI : IsDomain (T ⊗[B] K) := IsLocalization.isDomain_of_le_nonZeroDivisors _ hsub
  let e : T ⊗[B] K ≃ₐ[B] K ⊗[k] Ω := (Algebra.TensorProduct.comm B T K).trans
    ((Algebra.TensorProduct.cancelBaseChange k B K K Ω).restrictScalars B)
  exact e.toMulEquiv.isDomain_iff.mp inferInstance

/-- An algebra of positive dimension has a transcendental fraction.
If every fraction were algebraic, the affine algebra would already be
finite as a vector space over its base field. -/
theorem exists_transcendental_fraction_of_positive_dim
    (k B : Type) [Field k] [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    (d : ℕ) (hd : ringKrullDim B = (d : WithBot ℕ∞) + 1) :
    ∃ z : FractionRing B, Transcendental k z := by
  classical
  let K := FractionRing B
  by_contra h
  have ha (z : K) : IsAlgebraic k z := by
    by_contra hn
    exact h ⟨z, hn⟩
  let f := IsScalarTower.toAlgHom k B K
  letI : Algebra.IsIntegral k B := ⟨fun b =>
    (isIntegral_algHom_iff f (IsFractionRing.injective B K)).mp (ha (f b)).isIntegral⟩
  letI : Module.Finite k B := Algebra.IsIntegral.finite
  have hle := Ring.krullDimLE_iff.mp ((Module.finite_iff_krullDimLE_zero k B).mp inferInstance)
  rw [hd] at hle
  have impossible : d+1 ≤ 0 := by exact_mod_cast hle
  omega

/-- Apply the primitive affine model estimate to an arbitrary affine algebra,
including algebras not already presented as subalgebras of their function fields. -/
theorem geometric_point_threshold_of_generic_models
    (k B : Type) [Field k] [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    [IsDomain (B ⊗[k] AlgebraicClosure k)] (n : ℕ) (hd : ringKrullDim B = (n : WithBot ℕ∞)+1)
    (model : ∀ (K : Type) [Field K] [Algebra k K] [Algebra.EssFiniteType k K]
      [IsDomain (K ⊗[k] AlgebraicClosure k)]
      (A : Subalgebra k K) [Algebra.FiniteType k A] [IsFractionRing A K]
      (z : K), Transcendental k z → ∃ d : ℕ, ringKrullDim A = (d : WithBot ℕ∞)+1 ∧
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra k F] [Finite F],
      M ≤ Nat.card F → |(Nat.card (A →ₐ[k] F) : ℝ) / (Nat.card F : ℝ)^(d+1) - 1| ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra k F] [Finite F],
      M ≤ Nat.card F → |(Nat.card (B →ₐ[k] F) : ℝ) / (Nat.card F : ℝ)^(n+1) - 1| ≤ ε := by
  classical
  let φ : B →ₐ[k] B ⊗[k] AlgebraicClosure k := Algebra.TensorProduct.includeLeft
  letI : IsDomain B := Function.Injective.isDomain φ.toRingHom
    (Algebra.TensorProduct.includeLeft_injective (S := k) (algebraMap k (AlgebraicClosure k)).injective)
  let K := FractionRing B
  let f := IsScalarTower.toAlgHom k B K
  let A := f.range
  let e : B ≃ₐ[k] A := AlgEquiv.ofInjective f (IsFractionRing.injective B K)
  letI : Algebra.FiniteType k A := Algebra.FiniteType.of_surjective e.toAlgHom e.surjective
  letI : IsFractionRing A K := IsFractionRing.of_field A K fun z => by
    obtain ⟨x,y,_,h⟩ := IsFractionRing.div_surjective B z
    exact ⟨e x, e y, h.symm⟩
  letI : Algebra.EssFiniteType B K := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors B)
  letI : Algebra.EssFiniteType k K := Algebra.EssFiniteType.comp k B K
  letI : IsDomain (K ⊗[k] AlgebraicClosure k) := fraction_tensor_domain k B (AlgebraicClosure k)
  obtain ⟨z, hz⟩ := exists_transcendental_fraction_of_positive_dim k B n hd
  obtain ⟨d, hdim, hpoints⟩ := model K A z hz
  have hdim' := hd.symm.trans ((ringKrullDim_eq_of_ringEquiv e.toRingEquiv).trans hdim)
  have hnat : n + 1 = d + 1 := by exact_mod_cast hdim'
  intro ε hε
  obtain ⟨M,hM⟩ := hpoints ε hε
  refine ⟨M, fun F _ _ _ hF => ?_⟩
  rw [Nat.card_congr (AlgEquiv.arrowCongr e (AlgEquiv.refl (R := k) (A₁ := F))), hnat]
  exact hM F hF

end ProfiniteDomain.PointBounds

#print axioms ProfiniteDomain.PointBounds.fraction_tensor_domain
#print axioms ProfiniteDomain.PointBounds.exists_transcendental_fraction_of_positive_dim
#print axioms ProfiniteDomain.PointBounds.geometric_point_threshold_of_generic_models
