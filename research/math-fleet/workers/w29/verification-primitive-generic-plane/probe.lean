import OMAStatements.S_mo_361229

/-!
Extracted from AxiomMath/Stacks@012108f61d7f92a6ffc35ec3f263b6da5d438125, Apache-2.0.
Modified: comments/imports/citation attributes compressed and module sections closed.
The final minpoly proof uses explicit rational-function and separable base-change reducedness
in place of the much larger IsSeparablyGenerated/geometrically-reduced hierarchy.
No theorem statements are weakened. This is an unverified Lean 4.33.1 candidate.
The first section is only for standalone checking; omit it after CompactBertiniPort.lean.
-/

section StandaloneGeometricIrreducibleDefinition
section

universe u

section

open AlgebraicGeometry CategoryTheory CommRingCat TensorProduct

abbrev Algebra.IsGeometricallyIrreducible (k S : Type u) [Field k] [CommRing S]
    [Algebra k S] : Prop :=
  GeometricallyIrreducible (Spec.map (ofHom (algebraMap k S)))

theorem Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct
    (k S : Type u) [Field k] [CommRing S] [Algebra k S] :
    Algebra.IsGeometricallyIrreducible k S ↔
      ∀ (k' : Type u) [Field k'] [Algebra k k'],
        IrreducibleSpace (PrimeSpectrum (S ⊗[k] k')) := by
  rw [Algebra.IsGeometricallyIrreducible, geometricallyIrreducible_iff,
    geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  refine forall_congr' fun K => ?_
  exact ⟨fun h _ _ => ObjectProperty.prop_of_iso (fun X : Scheme => IrreducibleSpace X)
      (pullbackSpecIso k S K) (h ..),
    fun h _ _ => ObjectProperty.prop_of_iso (fun X : Scheme => IrreducibleSpace X)
      (pullbackSpecIso k S K).symm (h ..)⟩

theorem Algebra.isGeometricallyIrreducible_self (k : Type u) [Field k] :
    Algebra.IsGeometricallyIrreducible k k := by
  rw [Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct]
  intro K _ _
  have : IsDomain (k ⊗[k] K) := (Algebra.TensorProduct.lid k K).toMulEquiv.isDomain K
  infer_instance

theorem Algebra.isGeometricallyIrreducible_polynomial (k : Type u) [Field k] :
    Algebra.IsGeometricallyIrreducible k (Polynomial k) := by
  rw [Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct]
  intro K _ _
  have e : (Polynomial k ⊗[k] K) ≃ₐ[k] Polynomial K :=
    (Algebra.TensorProduct.comm k (Polynomial k) K).trans (polyEquivTensor k K).symm
  have : IsDomain (Polynomial k ⊗[k] K) := e.toMulEquiv.isDomain (Polynomial K)
  infer_instance

end
end
end StandaloneGeometricIrreducibleDefinition

section MinimalPrimeHelpers
variable (R : Type*) [CommSemiring R]

noncomputable def localizationProdMap :
    R →+* (∀ p : minimalPrimes R, @Localization.AtPrime R _ p.1 p.2.isPrime) :=
  RingHom.pi (fun p =>
    haveI : p.val.IsPrime := p.property.isPrime
    algebraMap R (Localization.AtPrime (p.val : Ideal R)))

@[simp]
theorem localizationProdMap_apply (x : R) (p : minimalPrimes R) :
    haveI := p.2.isPrime
    localizationProdMap R x p = algebraMap R (Localization.AtPrime p.1) x :=
  rfl

def zeroDivisorSet : Set R := { x : R | ∃ y : R, y ≠ 0 ∧ x * y = 0 }

variable {R} in

theorem mem_zeroDivisorSet {x : R} : x ∈ zeroDivisorSet R ↔ ∃ y, y ≠ 0 ∧ x * y = 0 := Iff.rfl

lemma nilradical_eq_sInf_minimalPrimes :
    nilradical R = sInf (minimalPrimes R) := by
  rw [nilradical_eq_sInf]
  refine le_antisymm (le_sInf fun p hp ↦ sInf_le hp.isPrime) (le_sInf fun p hp ↦ ?_)
  have : p.IsPrime := hp
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ p)
  exact (sInf_le hq).trans hqp

lemma sInf_minimalPrimes_eq_bot [IsReduced R] :
    sInf (minimalPrimes R) = (⊥ : Ideal R) :=
  (nilradical_eq_sInf_minimalPrimes R).symm.trans (nilradical_eq_zero R)

lemma eq_zero_iff_mem_all_minimalPrimes [IsReduced R] (x : R) :
    x = 0 ↔ ∀ p ∈ minimalPrimes R, x ∈ p := by
  refine ⟨fun hx p _ ↦ hx ▸ p.zero_mem, fun hx ↦ ?_⟩
  have hmem : x ∈ sInf (minimalPrimes R) := Submodule.mem_sInf.mpr hx
  rwa [sInf_minimalPrimes_eq_bot, Ideal.mem_bot] at hmem

lemma krullDimLE_localization_atPrime_minimal
    (p : Ideal R) (hp : p ∈ minimalPrimes R) :
    haveI : p.IsPrime := hp.isPrime
    Ring.KrullDimLE 0 (Localization.AtPrime p) :=
  have := hp.isPrime
  .of_isLocalization p hp _

lemma isField_localizationAtPrime_of_minimal (R : Type*) [CommRing R] [IsReduced R]
    (p : Ideal R) (hp : p ∈ minimalPrimes R) :
    haveI : p.IsPrime := hp.isPrime
    IsField (Localization.AtPrime p) := by
  have := hp.isPrime
  have := krullDimLE_localization_atPrime_minimal R p hp
  exact Ring.KrullDimLE.isField_of_isReduced

lemma algebraMap_eq_zero_iff_atPrime
    (p : Ideal R) [p.IsPrime] (x : R) :
    (algebraMap R (Localization.AtPrime p)) x = 0 ↔
      ∃ s : p.primeCompl, (s : R) * x = 0 :=
  IsLocalization.map_eq_zero_iff p.primeCompl (Localization.AtPrime p) x

lemma algebraMap_eq_zero_of_mem_minimalPrime (R : Type*) [CommRing R] [IsReduced R]
    (p : Ideal R) (hp : p ∈ minimalPrimes R) (x : R) (hx : x ∈ p) :
    haveI : p.IsPrime := hp.isPrime
    (algebraMap R (Localization.AtPrime p)) x = 0 := by
  have := hp.isPrime
  have hField := isField_localizationAtPrime_of_minimal R p hp
  by_contra hne
  obtain ⟨b, hb⟩ := hField.mul_inv_cancel hne
  exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p) p x).mp
    ⟨⟨_, b, hb, (hField.mul_comm _ _).trans hb⟩, rfl⟩ hx

lemma mem_prime_of_smul_eq_zero
    (p : Ideal R) [hp : p.IsPrime] (x s : R) (hs : s ∉ p) (h : s * x = 0) :
    x ∈ p :=
  (hp.mem_or_mem (h ▸ p.zero_mem : s * x ∈ p)).resolve_left hs

theorem localizationProdMap_injective (R : Type*) [CommRing R] [IsReduced R] :
    Function.Injective (localizationProdMap R) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine (eq_zero_iff_mem_all_minimalPrimes R x).mpr fun p hp ↦ ?_
  have := hp.isPrime
  obtain ⟨s, hs⟩ := (algebraMap_eq_zero_iff_atPrime R p x).mp (by simpa using congrFun hx ⟨p, hp⟩)
  exact mem_prime_of_smul_eq_zero R p x s s.property hs

theorem minimal_prime_reduced_localization_isField
    (R : Type*) [CommRing R] [IsReduced R] (p : Ideal R) [p.IsPrime]
    (hp : p ∈ minimalPrimes R) :
    IsField (Localization.AtPrime p) := by
  exact isField_localizationAtPrime_of_minimal R p hp
end MinimalPrimeHelpers

section SeparableBaseChange
section

open scoped TensorProduct

namespace Stacks.GeometricallyReduced.SeparableBaseChange

theorem _root_.isReduced_congr {R : Type*} {S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) : IsReduced R ↔ IsReduced S :=
  ⟨fun _ => isReduced_of_injective e.symm e.symm.injective,
    fun _ => isReduced_of_injective e e.injective⟩

private theorem isReduced_tensorProduct_comm {R A B : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] : IsReduced (A ⊗[R] B) ↔ IsReduced (B ⊗[R] A) :=
  isReduced_congr (Algebra.TensorProduct.comm R A B).toRingEquiv

theorem isReduced_tensorProduct_of_injective_left {R S A B : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [Module.Flat R S] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] (f : A →ₐ[R] B) (hf : Function.Injective f) (h : IsReduced (B ⊗[R] S)) :
    IsReduced (A ⊗[R] S) :=
  have := h
  isReduced_of_injective (Algebra.TensorProduct.map f (AlgHom.id R S))
    (Module.Flat.rTensor_preserves_injective_linearMap _ hf)

theorem isReduced_tensorProduct_of_injective_right {R A S B : Type*} [CommRing R]
    [CommRing A] [Algebra R A] [Module.Flat R A] [CommRing S] [CommRing B] [Algebra R S]
    [Algebra R B] (f : S →ₐ[R] B) (hf : Function.Injective f) (h : IsReduced (A ⊗[R] B)) :
    IsReduced (A ⊗[R] S) :=
  have := h
  isReduced_of_injective (Algebra.TensorProduct.map (AlgHom.id R A) f)
    (Module.Flat.lTensor_preserves_injective_linearMap _ hf)

theorem isReduced_tensorProduct_of_forall_fg_intermediateField
    {k L S : Type*} [Field k] [Field L] [Algebra k L] [CommRing S] [Algebra k S]
    (H : ∀ F : IntermediateField k L, F.FG → IsReduced (↥F ⊗[k] S)) :
    IsReduced (L ⊗[k] S) := by
  rw [isReduced_tensorProduct_comm]
  refine IsReduced.tensorProduct_of_flat_of_forall_fg fun B hB ↦ ?_
  obtain ⟨s, rfl⟩ := hB
  have hle : Algebra.adjoin k (s : Set L) ≤ (IntermediateField.adjoin k (s : Set L)).toSubalgebra :=
    IntermediateField.algebra_adjoin_le_adjoin k _
  refine isReduced_tensorProduct_of_injective_right (Subalgebra.inclusion hle)
    (Subalgebra.inclusion_injective hle) ?_
  rw [isReduced_tensorProduct_comm]
  exact H _ ⟨s, rfl⟩

theorem isReduced_tensorProduct_of_isNoetherianRing_of_finiteDimensional
    {F B C : Type*} [Field F] [Field B] [Algebra F B] [Algebra.IsSeparable F B]
    [FiniteDimensional F B] [CommRing C] [Algebra F C] [IsReduced C] [IsNoetherianRing C] :
    IsReduced (B ⊗[F] C) := by
  classical
  have : ∀ q : minimalPrimes C, (q : Ideal C).IsPrime := fun q ↦ q.2.1.1
  have : Fintype (minimalPrimes C) := (minimalPrimes.finite_of_isNoetherianRing C).fintype
  set L : minimalPrimes C → Type _ := fun q ↦ Localization.AtPrime (q : Ideal C)
  have hfac : ∀ q, IsReduced (B ⊗[F] L q) := fun q ↦ by
    let _ : Field (L q) := (minimal_prime_reduced_localization_isField C _ q.2).toField
    have : Algebra.FormallyUnramified F B := Algebra.FormallyUnramified.of_isSeparable F B
    rw [isReduced_tensorProduct_comm]
    exact Algebra.FormallyUnramified.isReduced_of_field (L q) _
  refine isReduced_tensorProduct_of_injective_right
    ((Algebra.ofId C (∀ q, L q)).restrictScalars F)
    (fun x y hxy ↦ localizationProdMap_injective C
      (funext fun q ↦ by simpa using congrFun hxy q)) ?_
  exact (isReduced_congr (Algebra.TensorProduct.piRight F F B L).toRingEquiv).2 inferInstance

theorem isReduced_tensorProduct_of_finiteDimensional
    {F B T : Type*} [Field F] [Field B] [Algebra F B] [Algebra.IsSeparable F B]
    [FiniteDimensional F B] [CommRing T] [Algebra F T] [IsReduced T] :
    IsReduced (B ⊗[F] T) := by
  refine IsReduced.tensorProduct_of_flat_of_forall_fg fun C hC ↦ ?_
  have : Algebra.FiniteType F ↥C := (Subalgebra.fg_iff_finiteType C).mp hC
  have : IsNoetherianRing ↥C := Algebra.FiniteType.isNoetherianRing F ↥C
  have : IsReduced ↥C := isReduced_of_injective C.val Subtype.val_injective
  exact isReduced_tensorProduct_of_isNoetherianRing_of_finiteDimensional

theorem isReduced_tensorProduct_of_isSeparable
    {F K T : Type*} [Field F] [Field K] [Algebra F K] [Algebra.IsSeparable F K]
    [CommRing T] [Algebra F T] [IsReduced T] :
    IsReduced (K ⊗[F] T) := by
  refine isReduced_tensorProduct_of_forall_fg_intermediateField fun M hM ↦ ?_
  obtain ⟨s, rfl⟩ := hM
  have : FiniteDimensional F ↥(IntermediateField.adjoin F (s : Set K)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  exact isReduced_tensorProduct_of_finiteDimensional

end Stacks.GeometricallyReduced.SeparableBaseChange
end
end SeparableBaseChange

section RationalFunctionReducedness
universe u v w
namespace Stacks.GeometricallyReduced.TestFields

open scoped TensorProduct
open Stacks.GeometricallyReduced.SeparableBaseChange

attribute [local instance] Algebra.TensorProduct.rightAlgebra

private theorem isReduced_tensorProduct_of_isLocalization {k T : Type*} {R A : Type w} [Field k]
    [CommRing R] [CommRing A] [CommRing T] [Algebra k R] [Algebra k A] [Algebra k T] [Algebra R A]
    [IsScalarTower k R A] (M : Submonoid R) [IsLocalization M A] (h : IsReduced (R ⊗[k] T)) :
    IsReduced (A ⊗[k] T) := by
  rw [isReduced_congr (Algebra.TensorProduct.cancelBaseChange k R A A T).symm.toRingEquiv]
  exact isReduced_localizationPreserves (Algebra.algebraMapSubmonoid (R ⊗[k] T) M) _ h

theorem isReduced_tensorProduct_fractionRing_mvPolynomial (k : Type u) [Field k]
    (σ : Type v) (S : Type w) [CommRing S] [Algebra k S] [IsReduced S] :
    IsReduced (FractionRing (MvPolynomial σ k) ⊗[k] S) := by
  have h : IsReduced (MvPolynomial σ k ⊗[k] S) :=
    isReduced_of_injective
      ((Algebra.TensorProduct.comm k (MvPolynomial σ k) S).trans
        ((MvPolynomial.algebraTensorAlgEquiv k S).restrictScalars k)) (AlgEquiv.injective _)
  exact isReduced_tensorProduct_of_isLocalization (nonZeroDivisors (MvPolynomial σ k)) h

end Stacks.GeometricallyReduced.TestFields
end RationalFunctionReducedness

section HypersurfaceTensorEquiv
open scoped TensorProduct
namespace MvPolynomial
noncomputable def quotientSpanTensorRingEquiv (D : Type*) [CommRing D] (ι : Type*) (k : Type*)
    [CommRing k] [Algebra D k] (P : MvPolynomial ι D) :
    (MvPolynomial ι D ⧸ Ideal.span {P}) ⊗[D] k ≃+*
      MvPolynomial ι k ⧸ Ideal.span {P.map (algebraMap D k)} :=
  let e : MvPolynomial ι D ⊗[D] k ≃+* MvPolynomial ι k :=
    (Algebra.TensorProduct.comm D (MvPolynomial ι D) k).toRingEquiv.trans
      (MvPolynomial.algebraTensorAlgEquiv D k).toRingEquiv
  have hmap : Ideal.span {P.map (algebraMap D k)} =
      ((Ideal.span {P}).map
        (algebraMap (MvPolynomial ι D) (MvPolynomial ι D ⊗[D] k))).map (e : _ →+* _) := by
    rw [Ideal.map_map, Ideal.map_span]
    congr 1
    simp only [Set.image_singleton, Set.singleton_eq_singleton_iff]
    change _ = e (algebraMap (MvPolynomial ι D) (MvPolynomial ι D ⊗[D] k) P)
    simp [e, Algebra.TensorProduct.algebraMap_apply]
  (Algebra.TensorProduct.quotientTensorEquiv (R := D) D k (MvPolynomial ι D)
    (Ideal.span {P})).toRingEquiv.trans (Ideal.quotientEquiv _ _ e hmap)
end MvPolynomial
end HypersurfaceTensorEquiv

section MinpolyAbsoluteIrreducibility
section

open Polynomial TensorProduct

namespace Polynomial

variable {E L : Type*} [Field E] [Field L] [Algebra E L] [Algebra E[X] L]
  [IsScalarTower E E[X] L]

theorem aeval_equivMvPolynomial (η : L) (f : Polynomial E[X]) :
    MvPolynomial.aeval ![algebraMap E[X] L X, η] (Bivariate.equivMvPolynomial E f) =
      aeval η f := by
  have h : (MvPolynomial.aeval ![algebraMap E[X] L X, η]).comp
      (Bivariate.equivMvPolynomial E).toAlgHom = (aeval η).restrictScalars E := by
    ext <;> simp
  exact DFunLike.congr_fun h f

variable [Module.IsTorsionFree E[X] L]

theorem aeval_equivMvPolynomial_eq_zero_iff {η : L} (hη : IsIntegral E[X] η)
    (f : MvPolynomial (Fin 2) E) :
    MvPolynomial.aeval ![algebraMap E[X] L X, η] f = 0 ↔
      Bivariate.equivMvPolynomial E (minpoly E[X] η) ∣ f := by
  obtain ⟨f, rfl⟩ := (Bivariate.equivMvPolynomial E).surjective f
  rw [aeval_equivMvPolynomial, minpoly.isIntegrallyClosed_dvd_iff hη, map_dvd_iff]

theorem irreducible_map_equivMvPolynomial_minpoly (Ω : Type*) [Field Ω] [Algebra E Ω]
    [IsDomain (L ⊗[E] Ω)] {η : L} (hη : IsIntegral E[X] η) :
    Irreducible ((Bivariate.equivMvPolynomial E (minpoly E[X] η)).map (algebraMap E Ω)) := by
  set R := Bivariate.equivMvPolynomial E (minpoly E[X] η)
  let q : MvPolynomial (Fin 2) E →ₐ[E] L := MvPolynomial.aeval ![algebraMap E[X] L X, η]
  have hker : ∀ f, q f = 0 ↔ f ∈ Ideal.span {R} := fun f =>
    (aeval_equivMvPolynomial_eq_zero_iff hη f).trans Ideal.mem_span_singleton.symm
  let q' : (MvPolynomial (Fin 2) E ⧸ Ideal.span {R}) →ₐ[E] L :=
    Ideal.Quotient.liftₐ (Ideal.span {R}) q fun f hf => (hker f).mpr hf
  have hq' : Function.Injective q' := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hker f).mp ha)
  have : IsDomain ((MvPolynomial (Fin 2) E ⧸ Ideal.span {R}) ⊗[E] Ω) :=
    (Module.Flat.rTensor_preserves_injective_linearMap q'.toLinearMap hq').isDomain
      (Algebra.TensorProduct.map q' (AlgHom.id E Ω)).toRingHom
  let e := MvPolynomial.quotientSpanTensorRingEquiv E (Fin 2) Ω R
  have : IsDomain (MvPolynomial (Fin 2) Ω ⧸ Ideal.span {R.map (algebraMap E Ω)}) :=
    e.symm.toMulEquiv.isDomain ((MvPolynomial (Fin 2) E ⧸ Ideal.span {R}) ⊗[E] Ω)
  have hprime : (Ideal.span {R.map (algebraMap E Ω)}).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  have hR : R ≠ 0 := by
    simpa [R] using minpoly.ne_zero hη
  have hne : R.map (algebraMap E Ω) ≠ 0 := fun h =>
    hR (MvPolynomial.map_injective _ (algebraMap E Ω).injective (by rw [h, map_zero]))
  exact ((Ideal.span_singleton_prime hne).mp hprime).irreducible

end Polynomial

namespace Polynomial

universe u

variable {E L : Type u} [Field E] [Field L] [Algebra E L] [Algebra E[X] L]
  [IsScalarTower E E[X] L]

theorem isDomain_tensorProduct_algebraicClosure_of_separable_root
    [hL : Algebra.IsGeometricallyIrreducible E L] (hτ : Transcendental E (algebraMap E[X] L X))
    {η : L} (hgen : IntermediateField.adjoin E {algebraMap E[X] L X, η} = ⊤) {Q : E[X][X]}
    (hQ : aeval η Q = 0) (hQ' : aeval η (derivative Q) ≠ 0) :
    IsDomain (L ⊗[E] AlgebraicClosure E) := by
  set τ := algebraMap E[X] L X
  set N := IntermediateField.adjoin E {τ}
  let φ : E[X] →ₐ[E] N := aeval (⟨τ, IntermediateField.mem_adjoin_simple_self E τ⟩ : N)
  let : Algebra E[X] N := φ.toRingHom.toAlgebra
  have hsc : IsScalarTower.toAlgHom E E[X] L = aeval τ := by
    apply Polynomial.algHom_ext
    simp [τ]
  have h2 : ∀ p : E[X], algebraMap E[X] L p = aeval τ p := fun p => DFunLike.congr_fun hsc p
  have hcomp : ∀ p : E[X], algebraMap N L (φ p) = algebraMap E[X] L p := by
    intro p
    rw [h2, ← aeval_algebraMap_apply]
    rfl
  have : IsScalarTower E[X] N L := IsScalarTower.of_algebraMap_eq fun p => (hcomp p).symm
  have hφinj : Function.Injective (algebraMap E[X] N) := by
    intro a b hab
    have := congrArg (algebraMap N L) hab
    change algebraMap N L (φ a) = algebraMap N L (φ b) at this
    rw [hcomp, hcomp, h2, h2] at this
    exact (transcendental_iff_injective.mp hτ) this
  have hQ0 : Q ≠ 0 := fun h => hQ' (by simp [h])
  have hsepη : IsSeparable N η := by
    have hroot : aeval η (Q.map (algebraMap E[X] N)) = 0 := by
      rw [aeval_map_algebraMap, hQ]
    have hint : IsIntegral N η :=
      (IsAlgebraic.isIntegral ⟨_, (Polynomial.map_ne_zero_iff hφinj).mpr hQ0, hroot⟩)
    obtain ⟨h, hh⟩ := minpoly.dvd N η hroot
    have h1 : aeval η (derivative (Q.map (algebraMap E[X] N))) ≠ 0 := by
      rwa [derivative_map, aeval_map_algebraMap]
    rw [hh, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero] at h1
    have h2 : derivative (minpoly N η) ≠ 0 := fun h0 => h1 (by rw [h0, map_zero, zero_mul])
    exact (separable_iff_derivative_ne_zero (minpoly.irreducible hint)).mpr h2
  have htop : IntermediateField.adjoin N {η} = ⊤ := by
    apply IntermediateField.restrictScalars_injective E
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, ← hgen,
      Set.singleton_union]
  have hsepL : Algebra.IsSeparable N L := by
    have h := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable N L).mpr hsepη
    rw [htop] at h
    exact AlgEquiv.Algebra.isSeparable IntermediateField.topEquiv
  have hind : AlgebraicIndependent E ((↑) : ({τ} : Set L) → L) :=
    algebraicIndependent_unique_type_iff.mpr hτ
  let e : FractionRing (MvPolynomial (({τ} : Set L) : Type u) E) ≃ₐ[E] N :=
    hind.aevalEquivField.trans (IntermediateField.equivOfEq (by rw [Subtype.range_coe]))
  have hNR : IsReduced (N ⊗[E] AlgebraicClosure E) :=
    (isReduced_congr (Algebra.TensorProduct.congr e.symm AlgEquiv.refl).toRingEquiv).2
      (Stacks.GeometricallyReduced.TestFields.isReduced_tensorProduct_fractionRing_mvPolynomial
        E (({τ} : Set L) : Type u) (AlgebraicClosure E))
  have hLR : IsReduced (L ⊗[E] AlgebraicClosure E) := by
    rw [isReduced_congr
      (Algebra.TensorProduct.cancelBaseChange E N L L (AlgebraicClosure E)).symm.toRingEquiv]
    exact Stacks.GeometricallyReduced.SeparableBaseChange.isReduced_tensorProduct_of_isSeparable
  have hbot : (⊥ : Ideal (L ⊗[E] AlgebraicClosure E)).IsPrime := by
    rw [← nilradical_eq_bot_iff.mpr hLR]
    exact PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp
      ((Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct E
        L).mp hL _)
  exact .of_bot_isPrime _

end Polynomial
end
end MinpolyAbsoluteIrreducibility



/-!
The tensor-domain prerequisite is copied unchanged from
AxiomMath/Stacks@012108f61d7f92a6ffc35ec3f263b6da5d438125,
StacksFrontier/RingTheory/GeometricallyIrreducible/SeparableClosure/SeparableTensor.lean,
Apache-2.0. The subsequent irreducibility and minimal-polynomial preservation proofs
are new. Omit the prerequisite when appending to the compact Bertini packet.
This is an unverified candidate.
-/
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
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


namespace Polynomial
open scoped TensorProduct

/-- Irreducibility survives an arbitrary purely transcendental scalar extension. -/
theorem irreducible_map_fractionRing_mvPolynomial
    (k : Type*) [Field k] (ι : Type*) {f : k[X]} (hf : Irreducible f) :
    Irreducible (f.map (algebraMap k (FractionRing (MvPolynomial ι k)))) := by
  classical
  let N := FractionRing (MvPolynomial ι k)
  letI : Fact (Irreducible f) := ⟨hf⟩
  haveI : IsDomain (AdjoinRoot f ⊗[k] N) :=
    finite_separableClosure_kernel_aux_domain k ι (AdjoinRoot f)
  haveI : IsDomain (N ⊗[k] AdjoinRoot f) :=
    (Algebra.TensorProduct.comm k N (AdjoinRoot f)).toMulEquiv.isDomain
      (AdjoinRoot f ⊗[k] N)
  let q : (N ⊗[k] k)[X] :=
    f.map (Algebra.TensorProduct.includeRight : k →ₐ[k] N ⊗[k] k).toRingHom
  let e : N ⊗[k] k ≃ₐ[N] N := Algebra.TensorProduct.rid k N N
  have hmap : q.map e.toRingHom = f.map (algebraMap k N) := by
    dsimp only [q]
    rw [Polynomial.map_map]
    congr 1
    ext x
    simp [e, Algebra.TensorProduct.includeRight_apply, Algebra.smul_def]
  let e1 : N ⊗[k] AdjoinRoot f ≃ₐ[N] AdjoinRoot q :=
    AdjoinRoot.tensorAlgEquiv (R := k) (S := k) (T := N) f q rfl
  let e2 : AdjoinRoot q ≃ₐ[N] AdjoinRoot (f.map (algebraMap k N)) :=
    AdjoinRoot.mapAlgEquiv e q _ (Associated.of_eq hmap)
  haveI : IsDomain (AdjoinRoot (f.map (algebraMap k N))) :=
    (e1.trans e2).symm.toMulEquiv.isDomain (N ⊗[k] AdjoinRoot f)
  have hprime : (Ideal.span {f.map (algebraMap k N)} : Ideal N[X]).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp
      (inferInstanceAs (IsDomain (AdjoinRoot (f.map (algebraMap k N)))))
  have hne : f.map (algebraMap k N) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap k N).injective).mpr hf.ne_zero
  exact ((Ideal.span_singleton_prime hne).mp hprime).irreducible

/-- A field generated by algebraically independent elements preserves irreducibility. -/
theorem irreducible_map_adjoin_of_algebraicIndependent
    {k L : Type*} [Field k] [Field L] [Algebra k L]
    {ι : Type*} {r : ι → L} (hr : AlgebraicIndependent k r)
    {f : k[X]} (hf : Irreducible f) :
    Irreducible (f.map (algebraMap k (IntermediateField.adjoin k (Set.range r)))) := by
  let N := FractionRing (MvPolynomial ι k)
  let e : N ≃ₐ[k] IntermediateField.adjoin k (Set.range r) := hr.aevalEquivField
  have hmap : (f.map (algebraMap k N)).map e.toRingHom =
      f.map (algebraMap k (IntermediateField.adjoin k (Set.range r))) := by
    rw [Polynomial.map_map]
    congr 1
    ext x
    exact congrArg
      (fun z : IntermediateField.adjoin k (Set.range r) => (z : L)) (e.commutes x)
  rw [← hmap]
  exact (irreducible_map_fractionRing_mvPolynomial k ι hf).map (Polynomial.mapAlgEquiv e)

/-- The whole monic polynomial remains the minimal polynomial after adjoining
independent parameters; this rules out replacing it by a proper generic factor. -/
theorem minpoly_eq_map_adjoin_of_algebraicIndependent
    {k L : Type*} [Field k] [Field L] [Algebra k L]
    {ι : Type*} {r : ι → L} (hr : AlgebraicIndependent k r)
    {f : k[X]} (hf : Irreducible f) (hm : f.Monic) {y : L} (hy : aeval y f = 0) :
    minpoly (IntermediateField.adjoin k (Set.range r)) y =
      f.map (algebraMap k (IntermediateField.adjoin k (Set.range r))) := by
  symm
  apply minpoly.eq_of_irreducible_of_monic
    (irreducible_map_adjoin_of_algebraicIndependent hr hf)
  · rwa [aeval_map_algebraMap]
  · exact hm.map _

end Polynomial


/-!
Exact coordinate-field identity for the generic-line minimal-polynomial bridge.
New proof using only pinned Mathlib. This is an unverified candidate.
-/
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

namespace ProfiniteDomain.GenericLine

/-- The generic line base field is exactly the original coordinate field with the
independent denominator and slope parameters adjoined. The intercepts contribute
no additional generators after the line variable is adjoined. -/
theorem coordinate_field_eq
    {k K E L : Type*} [Field k] [Field K] [Field E] [Field L]
    [Algebra k K] [Algebra k E] [Algebra k L] [Algebra K L] [Algebra E L]
    [IsScalarTower k K L] [IsScalarTower k E L]
    {n : ℕ} (t : Fin (n + 1) → K) (p : Fin n → Fin 3 → E)
    (hpind : AlgebraicIndependent k (fun q : Fin n × Fin 3 => p q.1 q.2))
    (hpgen : IntermediateField.adjoin k
      (Set.range fun q : Fin n × Fin 3 => p q.1 q.2) = ⊤)
    (hrel : ∀ i, algebraMap K L (t i.succ) * algebraMap E L (p i 0) =
      algebraMap E L (p i 2) + algebraMap E L (p i 1) * algebraMap K L (t 0)) :
    (IntermediateField.adjoin E {algebraMap K L (t 0)}).restrictScalars k =
      IntermediateField.adjoin k
        (Set.range (algebraMap K L ∘ t) ∪
          Set.range (fun q : Fin n × Fin 2 =>
            algebraMap E L (p q.1 q.2.castSucc))) := by
  classical
  let τ := algebraMap K L (t 0)
  let N := IntermediateField.adjoin E {τ}
  let D := IntermediateField.adjoin k
    (Set.range (algebraMap K L ∘ t) ∪
      Set.range (fun q : Fin n × Fin 2 => algebraMap E L (p q.1 q.2.castSucc)))
  have htD (i : Fin (n + 1)) : algebraMap K L (t i) ∈ D :=
    IntermediateField.subset_adjoin k _ (Set.mem_union_left _ ⟨i, rfl⟩)
  have hrD (q : Fin n × Fin 2) : algebraMap E L (p q.1 q.2.castSucc) ∈ D :=
    IntermediateField.subset_adjoin k _ (Set.mem_union_right _ ⟨q, rfl⟩)
  have hp0 (i : Fin n) : p i 0 ≠ 0 := by
    intro h
    have hX : (MvPolynomial.X (i, (0 : Fin 3)) : MvPolynomial (Fin n × Fin 3) k) = 0 :=
      hpind (by simp [h])
    exact MvPolynomial.X_ne_zero (i, (0 : Fin 3)) hX
  have hpD (q : Fin n × Fin 3) : algebraMap E L (p q.1 q.2) ∈ D := by
    rcases q with ⟨i, j⟩
    fin_cases j
    · exact hrD (i, 0)
    · exact hrD (i, 1)
    · have heq : algebraMap E L (p i 2) =
          algebraMap K L (t i.succ) * algebraMap E L (p i 0) -
            algebraMap E L (p i 1) * τ := by
        rw [hrel]
        dsimp only [τ]
        ring
      change algebraMap E L (p i 2) ∈ D
      rw [heq]
      exact D.sub_mem (D.mul_mem (htD i.succ) (hrD (i, 0)))
        (D.mul_mem (hrD (i, 1)) (htD 0))
  have hE : ∀ e : E, algebraMap E L e ∈ D := by
    have hp_le : IntermediateField.adjoin k
        (Set.range (algebraMap E L ∘ (fun q : Fin n × Fin 3 => p q.1 q.2))) ≤ D :=
      IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨q, rfl⟩; exact hpD q)
    intro e
    have he : e ∈ IntermediateField.adjoin k
        (Set.range fun q : Fin n × Fin 3 => p q.1 q.2) :=
      hpgen ▸ IntermediateField.mem_top
    have hmap : IsScalarTower.toAlgHom k E L e ∈
        (IntermediateField.adjoin k
          (Set.range fun q : Fin n × Fin 3 => p q.1 q.2)).map
            (IsScalarTower.toAlgHom k E L) := ⟨e, he, rfl⟩
    rw [IntermediateField.adjoin_map, ← Set.range_comp] at hmap
    exact hp_le hmap
  have hτN : τ ∈ N := IntermediateField.mem_adjoin_simple_self E τ
  have htN (i : Fin (n + 1)) : algebraMap K L (t i) ∈ N := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hτN
    · have h0 : algebraMap E L (p j 0) ≠ 0 := fun h =>
        hp0 j ((algebraMap E L).injective (h.trans (map_zero _).symm))
      have heq : algebraMap K L (t j.succ) =
          (algebraMap E L (p j 2) + algebraMap E L (p j 1) * τ) /
            algebraMap E L (p j 0) :=
        (eq_div_iff h0).mpr (hrel j)
      rw [heq]
      exact N.div_mem
        (N.add_mem (N.algebraMap_mem (p j 2))
          (N.mul_mem (N.algebraMap_mem (p j 1)) hτN))
        (N.algebraMap_mem (p j 0))
  change N.restrictScalars k = D
  refine le_antisymm ?_ ?_
  · have hND : N.toSubfield ≤ D.toSubfield :=
      IntermediateField.adjoin_le_subfield E {τ}
        (by rintro _ ⟨e, rfl⟩; exact hE e)
        (Set.singleton_subset_iff.mpr (htD 0))
    exact fun z hz => hND hz
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (⟨i, rfl⟩ | ⟨q, rfl⟩)
    · exact htN i
    · exact N.algebraMap_mem (p q.1 q.2.castSucc)

end ProfiniteDomain.GenericLine



namespace ProfiniteDomain.GenericLine

open Polynomial

/-- The literal polynomial substitution defined by scaled affine lines. -/
noncomputable def genericLinePolynomialCoordinates {E : Type*} [Field E] {n : ℕ}
    (p : Fin n → Fin 3 → E) : Fin (n + 1) → E[X] :=
  Fin.cons X fun i => C (p i 2 / p i 0) + C (p i 1 / p i 0) * X

/-- The equality of the two fields generated by the original coordinates and the
line parameters, with the coefficient field restriction made explicit. -/
theorem adjoin_parameters_restrictScalars
    {k M L : Type*} [Field k] [Field M] [Field L]
    [Algebra k M] [Algebra k L] [Algebra M L] [IsScalarTower k M L]
    {ι : Type*} {t : ι → M}
    (ht : IntermediateField.adjoin k (Set.range t) = ⊤) (T : Set L) :
    IntermediateField.adjoin k (Set.range (algebraMap M L ∘ t) ∪ T) =
      (IntermediateField.adjoin M T).restrictScalars k := by
  set D := IntermediateField.adjoin k (Set.range (algebraMap M L ∘ t) ∪ T)
  refine le_antisymm ?_ fun z hz => ?_
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | hT)
    · exact IntermediateField.algebraMap_mem _ (t i)
    · exact IntermediateField.subset_adjoin M T hT
  · have hM : ∀ e : M, algebraMap M L e ∈ D := by
      intro e
      have he : e ∈ IntermediateField.adjoin k (Set.range t) :=
        ht ▸ IntermediateField.mem_top
      have hmap : IsScalarTower.toAlgHom k M L e ∈
          (IntermediateField.adjoin k (Set.range t)).map
            (IsScalarTower.toAlgHom k M L) := ⟨e, he, rfl⟩
      rw [IntermediateField.adjoin_map, ← Set.range_comp] at hmap
      exact IntermediateField.adjoin.mono k _ _ Set.subset_union_left hmap
    have hle : (IntermediateField.adjoin M T).toSubfield ≤ D.toSubfield := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.mpr ?_
      rintro _ (⟨e, rfl⟩ | hT)
      · exact hM e
      · exact IntermediateField.subset_adjoin k _ (Set.mem_union_right _ hT)
    exact hle hz

/-- Evaluating the generic substitution recovers every original coordinate. -/
theorem eval_genericLinePolynomialCoordinates
    {k M E L : Type*} [Field k] [Field M] [Field E] [Field L]
    [Algebra k M] [Algebra k E] [Algebra k L] [Algebra M L] [Algebra E L]
    [IsScalarTower k M L] [IsScalarTower k E L]
    {n : ℕ} {t : Fin (n + 1) → M} {p : Fin n → Fin 3 → E}
    (hp : ∀ i, p i 0 ≠ 0)
    (hrel : ∀ i, algebraMap M L (t i.succ) * algebraMap E L (p i 0) =
      algebraMap E L (p i 2) + algebraMap E L (p i 1) * algebraMap M L (t 0))
    (f : MvPolynomial (Fin (n + 1)) k) :
    aeval (algebraMap M L (t 0))
        (MvPolynomial.aeval (genericLinePolynomialCoordinates p) f) =
      algebraMap M L (MvPolynomial.aeval t f) := by
  have key :
      ((aeval (algebraMap M L (t 0))).restrictScalars k).comp
          (MvPolynomial.aeval (genericLinePolynomialCoordinates p)) =
        (IsScalarTower.toAlgHom k M L).comp (MvPolynomial.aeval t) := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [genericLinePolynomialCoordinates]
    · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X,
        genericLinePolynomialCoordinates, Fin.cons_succ, AlgHom.restrictScalars_apply,
        map_add, map_mul, aeval_C, aeval_X, IsScalarTower.coe_toAlgHom', map_div₀]
      rw [div_mul_eq_mul_div, ← add_div,
        div_eq_iff ((map_ne_zero_iff _ (algebraMap E L).injective).mpr (hp j)), hrel j]
  exact DFunLike.congr_fun key f

/-- The entire generic line polynomial stays irreducible. The pure-transcendental
parameter field is identified with E(t₀), so no proper irreducible factor is selected. -/
theorem genericLine_wholePolynomial_irreducible
    {k M E L : Type*} [Field k] [Field M] [Field E] [Field L]
    [Algebra k M] [Algebra k E] [Algebra k L] [Algebra M L] [Algebra E L]
    [IsScalarTower k M L] [IsScalarTower k E L]
    {n : ℕ} (t : Fin (n + 1) → M) (p : Fin n → Fin 3 → E)
    (htgen : IntermediateField.adjoin k (Set.range t) = ⊤)
    (hpind : AlgebraicIndependent k (fun q : Fin n × Fin 3 => p q.1 q.2))
    (hpgen : IntermediateField.adjoin k
      (Set.range fun q : Fin n × Fin 3 => p q.1 q.2) = ⊤)
    (hrind : AlgebraicIndependent M
      (fun q : Fin n × Fin 2 => algebraMap E L (p q.1 q.2.castSucc)))
    (hrel : ∀ i, algebraMap M L (t i.succ) * algebraMap E L (p i 0) =
      algebraMap E L (p i 2) + algebraMap E L (p i 1) * algebraMap M L (t 0))
    (hτ : Transcendental E (algebraMap M L (t 0)))
    (P : Polynomial (MvPolynomial (Fin (n + 1)) k)) (hPm : P.Monic)
    (hPi : Irreducible (P.map (MvPolynomial.aeval t).toRingHom)) :
    Irreducible (P.map
      (MvPolynomial.aeval (genericLinePolynomialCoordinates p)).toRingHom) := by
  classical
  let τ := algebraMap M L (t 0)
  let r : Fin n × Fin 2 → L := fun q => algebraMap E L (p q.1 q.2.castSucc)
  let N := IntermediateField.adjoin M (Set.range r)
  let S := IntermediateField.adjoin E {τ}
  have hN :
      IntermediateField.adjoin k (Set.range (algebraMap M L ∘ t) ∪ Set.range r) =
        N.restrictScalars k :=
    adjoin_parameters_restrictScalars htgen (Set.range r)
  have hS : S.restrictScalars k =
      IntermediateField.adjoin k (Set.range (algebraMap M L ∘ t) ∪ Set.range r) :=
    coordinate_field_eq t p hpind hpgen hrel
  have hmem (z : L) : z ∈ N ↔ z ∈ S := by
    change z ∈ N.restrictScalars k ↔ z ∈ S.restrictScalars k
    rw [← hN, hS]
  let e : N ≃+* S :=
    { toFun := fun z => ⟨z, (hmem z).mp z.property⟩
      invFun := fun z => ⟨z, (hmem z).mpr z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let φ : E[X] →ₐ[E] S :=
    aeval (⟨τ, IntermediateField.mem_adjoin_simple_self E τ⟩ : S)
  have hφ (f : E[X]) : algebraMap S L (φ f) = aeval τ f := by
    rw [← aeval_algebraMap_apply]
    rfl
  have hφinj : Function.Injective φ := by
    intro a b hab
    apply transcendental_iff_injective.mp hτ
    have h := congrArg (algebraMap S L) hab
    rwa [hφ, hφ] at h
  let Q := P.map (MvPolynomial.aeval (genericLinePolynomialCoordinates p)).toRingHom
  let f := P.map (MvPolynomial.aeval t).toRingHom
  have hi : Irreducible (f.map (algebraMap M N)) :=
    Polynomial.irreducible_map_adjoin_of_algebraicIndependent hrind hPi
  have hmap : Q.map φ.toRingHom = (f.map (algebraMap M N)).map e.toRingHom := by
    apply Polynomial.map_injective (algebraMap S L) (algebraMap S L).injective
    simp only [Q, f, Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro a
    change algebraMap S L
        (φ (MvPolynomial.aeval (genericLinePolynomialCoordinates p) a)) =
      algebraMap S L (e (algebraMap M N (MvPolynomial.aeval t a)))
    rw [hφ]
    change aeval τ (MvPolynomial.aeval (genericLinePolynomialCoordinates p) a) =
      algebraMap M L (MvPolynomial.aeval t a)
    exact eval_genericLinePolynomialCoordinates (fun i => hpind.ne_zero (i, 0)) hrel a
  apply (hPm.map _).isPrimitive.irreducible_of_irreducible_map_of_injective hφinj
  rw [hmap]
  exact hi.map (Polynomial.mapEquiv e)

end ProfiniteDomain.GenericLine

namespace Polynomial

universe u

/-- Over an integrally closed domain, a monic irreducible polynomial vanishing at
an element of a torsion-free domain is its entire minimal polynomial. -/
theorem eq_minpoly_of_irreducible_monic_integrallyClosed
    {R A : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing A] [IsDomain A] [Algebra R A] [Module.IsTorsionFree R A]
    {p : R[X]} {y : A} (hi : Irreducible p) (hm : p.Monic)
    (hy : aeval y p = 0) : p = minpoly R y := by
  have hint : IsIntegral R y := ⟨p, hm, hy⟩
  obtain ⟨q, hq⟩ := minpoly.isIntegrallyClosed_dvd hint hy
  exact eq_of_monic_of_associated hm (minpoly.monic hint) <|
    mul_one (minpoly R y) ▸ hq.symm ▸ Associated.mul_left _
      (associated_one_iff_isUnit.2 <|
        (hi.isUnit_or_isUnit hq).resolve_left (minpoly.not_isUnit R y))

/-- Joining whole-polynomial irreducibility with the verified geometric tensor
bridge gives absolute irreducibility of that same plane polynomial. -/
theorem absolutelyIrreducible_of_whole_monic_separable_root
    {E L : Type u} [Field E] [Field L] [Algebra E L] [Algebra E[X] L]
    [IsScalarTower E E[X] L] [Module.IsTorsionFree E[X] L]
    [Algebra.IsGeometricallyIrreducible E L]
    (hτ : Transcendental E (algebraMap E[X] L X))
    {y : L} (hgen : IntermediateField.adjoin E {algebraMap E[X] L X, y} = ⊤)
    {Q : E[X][X]} (hi : Irreducible Q) (hm : Q.Monic)
    (hy : aeval y Q = 0) (hsep : aeval y (derivative Q) ≠ 0) :
    Irreducible ((Bivariate.equivMvPolynomial E Q).map
      (algebraMap E (AlgebraicClosure E))) := by
  haveI : IsDomain (L ⊗[E] AlgebraicClosure E) :=
    isDomain_tensorProduct_algebraicClosure_of_separable_root hτ hgen hy hsep
  rw [eq_minpoly_of_irreducible_monic_integrallyClosed hi hm hy]
  exact irreducible_map_equivMvPolynomial_minpoly (AlgebraicClosure E) ⟨Q, hm, hy⟩

end Polynomial



/-! Coordinate-field inputs for the actual primitive generic-line construction.
The fraction-field setup follows PrimitiveHypersurfaceModel.lean from
AxiomMath/Stacks@012108f61d7f92a6ffc35ec3f263b6da5d438125, Apache-2.0.
The generation and irreducibility declarations below are new. -/
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

namespace ProfiniteDomain.GenericLine
open Polynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {ι : Type*}

/-- The original coordinates as elements of their generated field. -/
def coordinatesInAdjoin (t : ι → K) :
    ι → IntermediateField.adjoin k (Set.range t) :=
  fun i => ⟨t i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩

theorem coordinatesInAdjoin_generate (t : ι → K) :
    IntermediateField.adjoin k (Set.range (coordinatesInAdjoin (k := k) t)) = ⊤ := by
  let M := IntermediateField.adjoin k (Set.range t)
  let N := IntermediateField.adjoin k (Set.range (coordinatesInAdjoin (k := k) t))
  have hmap : N.map M.val = M := by
    dsimp only [N]
    rw [IntermediateField.adjoin_map]
    have hrange : M.val '' Set.range (coordinatesInAdjoin (k := k) t) = Set.range t := by
      ext x
      constructor
      · rintro ⟨z, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨coordinatesInAdjoin (k := k) t i, ⟨i, rfl⟩, rfl⟩
    rw [hrange]
  refine top_le_iff.mp fun z _ => ?_
  have hz : (z : K) ∈ N.map M.val := hmap.symm ▸ z.property
  obtain ⟨w, hw, hweq⟩ := hz
  have hwz : w = z := Subtype.ext hweq
  exact hwz ▸ hw

/-- The primitive polynomial is irreducible over the actual field generated by
its coordinates; the kernel equality fixes the whole polynomial. -/
theorem primitive_polynomial_irreducible_over_coordinateField
    (t : ι → K) (ht : AlgebraicIndependent k t) {y : K}
    {P : Polynomial (MvPolynomial ι k)} (hP : P.Monic)
    (hker : ∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f) :
    Irreducible (P.map
      (MvPolynomial.aeval (coordinatesInAdjoin (k := k) t)).toRingHom) := by
  classical
  let R := MvPolynomial ι k
  let M := IntermediateField.adjoin k (Set.range t)
  let tM : ι → M := coordinatesInAdjoin (k := k) t
  letI : Algebra R M := (MvPolynomial.aeval tM).toAlgebra
  have hval : ∀ f : R, (algebraMap R M f : K) = MvPolynomial.aeval t f := by
    intro f
    show (IsScalarTower.toAlgHom k M K) (MvPolynomial.aeval tM f) = _
    rw [MvPolynomial.comp_aeval_apply]
    rfl
  have hinj : Function.Injective (algebraMap R M) := fun a b hab =>
    ht (by rw [← hval, ← hval, hab])
  haveI : FaithfulSMul R M := (faithfulSMul_iff_algebraMap_injective R M).mpr hinj
  haveI : IsFractionRing R M := by
    refine IsFractionRing.of_field R M fun w => ?_
    obtain ⟨r, hr, q, hq, hw⟩ := IntermediateField.mem_adjoin_iff_div.mp w.2
    rw [Algebra.adjoin_range_eq_range_aeval] at hr hq
    obtain ⟨a, rfl⟩ := hr
    obtain ⟨b, rfl⟩ := hq
    refine ⟨a, b, Subtype.ext ?_⟩
    rw [hw, IntermediateField.coe_div, hval, hval]
    rfl
  letI : Algebra R K := ((algebraMap M K).comp (algebraMap R M)).toAlgebra
  haveI : IsScalarTower R M K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hAeq : (MvPolynomial.aeval t).toRingHom = algebraMap R K :=
    RingHom.ext fun f => (hval f).symm
  haveI : Module.IsTorsionFree R K := by
    rwa [Module.isTorsionFree_iff_algebraMap_injective, ← hAeq]
  have hroot : aeval y P = 0 := by
    rw [aeval_def, ← hAeq]
    exact (hker P).mpr dvd_rfl
  have hint : IsIntegral R y := ⟨P, hP, hroot⟩
  have hPdiv : P ∣ minpoly R y := (hker _).mp (by
    rw [hAeq, ← aeval_def, minpoly.aeval])
  have hminDiv : minpoly R y ∣ P := minpoly.isIntegrallyClosed_dvd hint hroot
  have hmin : P = minpoly R y :=
    Polynomial.eq_of_monic_of_associated hP (minpoly.monic hint)
      (associated_of_dvd_dvd hPdiv hminDiv)
  have hintM : IsIntegral M y := ⟨P.map (algebraMap R M), hP.map _, by
    rw [eval₂_map]
    exact hroot⟩
  change Irreducible (P.map (algebraMap R M))
  rw [hmin, ← minpoly.isIntegrallyClosed_eq_field_fractions' M hint]
  exact minpoly.irreducible hintM

end ProfiniteDomain.GenericLine



/-! Primitive-model to whole generic plane equation.
The two adjoin-generation proofs below are adapted from
AxiomMath/Stacks@012108f61d7f92a6ffc35ec3f263b6da5d438125,
BertiniGenericLine.lean and PointsOfLargeDegree.lean, Apache-2.0.
The final theorem composes the verified whole-polynomial and coordinate-field
bridges with the exact primitive-model kernel and separability equations. -/

namespace ProfiniteDomain.GenericLine
universe u
open Polynomial

variable {k K E L : Type u} [Field k] [Field K] [Field E] [Field L]
  [Algebra k K] [Algebra k E] [Algebra k L] [Algebra K L] [Algebra E L]
  [IsScalarTower k K L] [IsScalarTower k E L]

theorem primitive_adjoin_top_of_image_subset
    {S : Set K} (hS : IntermediateField.adjoin k S = ⊤)
    (h : IntermediateField.adjoin E (Set.range (algebraMap K L)) = ⊤) {T : Set L}
    (hST : algebraMap K L '' S ⊆ IntermediateField.adjoin E T) :
    IntermediateField.adjoin E T = ⊤ := by
  refine top_le_iff.mp (h.symm.trans_le ?_)
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨z, rfl⟩
  have hz : z ∈ IntermediateField.adjoin k S := hS ▸ IntermediateField.mem_top
  have hmap : IsScalarTower.toAlgHom k K L z ∈
      (IntermediateField.adjoin k S).map (IsScalarTower.toAlgHom k K L) := ⟨z, hz, rfl⟩
  rw [IntermediateField.adjoin_map] at hmap
  have hle : IntermediateField.adjoin k (IsScalarTower.toAlgHom k K L '' S) ≤
      (IntermediateField.adjoin E T).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    exact hST
  exact hle hmap

theorem primitive_adjoin_pair_top_of_coordinates
    {n : ℕ} {t : Fin n → K} {y : K}
    (hgen : IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤)
    (hLgen : IntermediateField.adjoin E (Set.range (algebraMap K L)) = ⊤) {τ : L}
    (hτ : ∀ i, ∃ q : E[X], algebraMap K L (t i) = aeval τ q) :
    IntermediateField.adjoin E {τ, algebraMap K L y} = ⊤ := by
  refine primitive_adjoin_top_of_image_subset hgen hLgen ?_
  rintro _ ⟨w, hw, rfl⟩
  rcases hw with ⟨i, rfl⟩ | hw
  · obtain ⟨q, hq⟩ := hτ i
    rw [hq]
    exact IntermediateField.algebra_adjoin_le_adjoin E _
      (Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
        (Polynomial.aeval_mem_adjoin_singleton E τ))
  · rw [Set.mem_singleton_iff.mp hw]
    exact IntermediateField.subset_adjoin E _ (Set.mem_insert_of_mem _ rfl)

/-- The entire generic plane equation of an exact primitive hypersurface model
is absolutely irreducible. Every hypothesis is supplied by the primitive-model
construction or the strengthened generic-Bertini construction. -/
theorem genericLine_absolutelyIrreducible_of_primitive_model
    [Algebra.IsGeometricallyIrreducible E L]
    {n : ℕ} (t : Fin (n + 1) → K) (ht : AlgebraicIndependent k t)
    (y : K) (P : Polynomial (MvPolynomial (Fin (n + 1)) k)) (hPm : P.Monic)
    (hker : ∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f)
    (hder : eval₂ (MvPolynomial.aeval t).toRingHom y (derivative P) ≠ 0)
    (hgen : IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤)
    (p : Fin n → Fin 3 → E)
    (hpind : AlgebraicIndependent k (fun q : Fin n × Fin 3 => p q.1 q.2))
    (hpgen : IntermediateField.adjoin k
      (Set.range fun q : Fin n × Fin 3 => p q.1 q.2) = ⊤)
    (hLgen : IntermediateField.adjoin E (Set.range (algebraMap K L)) = ⊤)
    (hrind : AlgebraicIndependent K
      (fun q : Fin n × Fin 2 => algebraMap E L (p q.1 q.2.castSucc)))
    (hrel : ∀ i, algebraMap K L (t i.succ) * algebraMap E L (p i 0) =
      algebraMap E L (p i 2) + algebraMap E L (p i 1) * algebraMap K L (t 0))
    (hτ : Transcendental E (algebraMap K L (t 0))) :
    Irreducible ((Bivariate.equivMvPolynomial E
      (P.map (MvPolynomial.aeval (genericLinePolynomialCoordinates p)).toRingHom)).map
        (algebraMap E (AlgebraicClosure E))) := by
  classical
  let M := IntermediateField.adjoin k (Set.range t)
  let tM : Fin (n + 1) → M := coordinatesInAdjoin (k := k) t
  letI : Algebra M L := ((algebraMap K L).comp (algebraMap M K)).toAlgebra
  haveI : IsScalarTower M K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower k M L := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k L c = algebraMap K L (algebraMap M K (algebraMap k M c))
    rw [← IsScalarTower.algebraMap_apply k M K, ← IsScalarTower.algebraMap_apply k K L]
  have hrindM : AlgebraicIndependent M
      (fun q : Fin n × Fin 2 => algebraMap E L (p q.1 q.2.castSucc)) :=
    AlgebraicIndependent.restrictScalars (R := M) (algebraMap M K).injective hrind
  have hQi : Irreducible (P.map
      (MvPolynomial.aeval (genericLinePolynomialCoordinates p)).toRingHom) :=
    genericLine_wholePolynomial_irreducible tM p
      (coordinatesInAdjoin_generate (k := k) t) hpind hpgen hrindM
      hrel hτ P hPm
      (primitive_polynomial_irreducible_over_coordinateField t ht hPm hker)
  let τ := algebraMap K L (t 0)
  let η := algebraMap K L y
  letI : Algebra E[X] L := (Polynomial.aeval τ).toRingHom.toAlgebra
  have hτX : algebraMap E[X] L X = τ := by simp [RingHom.algebraMap_toAlgebra]
  haveI : IsScalarTower E E[X] L := IsScalarTower.of_algebraMap_eq fun c => by
    simp [RingHom.algebraMap_toAlgebra]
  let Λ : Fin (n + 1) → E[X] := genericLinePolynomialCoordinates p
  have hΛ : ∀ f : MvPolynomial (Fin (n + 1)) k,
      aeval τ (MvPolynomial.aeval Λ f) = algebraMap K L (MvPolynomial.aeval t f) :=
    eval_genericLinePolynomialCoordinates (fun i => hpind.ne_zero (i, 0)) hrel
  have hev : ∀ f : Polynomial (MvPolynomial (Fin (n + 1)) k),
      aeval η (f.map (MvPolynomial.aeval Λ).toRingHom) =
        algebraMap K L (eval₂ (MvPolynomial.aeval t).toRingHom y f) := by
    intro f
    rw [aeval_def, eval₂_map, hom_eval₂]
    congr 1
    exact RingHom.ext hΛ
  let Q := P.map (MvPolynomial.aeval Λ).toRingHom
  have hQ : aeval η Q = 0 := by
    rw [hev, (hker P).mpr dvd_rfl, map_zero]
  have hQ' : aeval η (derivative Q) ≠ 0 := by
    rw [derivative_map, hev]
    exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr hder
  have hgenL : IntermediateField.adjoin E {algebraMap E[X] L X, η} = ⊤ := by
    rw [hτX]
    exact primitive_adjoin_pair_top_of_coordinates hgen hLgen fun i =>
      ⟨Λ i, by simpa using (hΛ (MvPolynomial.X i)).symm⟩
  haveI : Module.IsTorsionFree E[X] L := by
    rw [Module.isTorsionFree_iff_algebraMap_injective]
    exact transcendental_iff_injective.mp hτ
  have hτ' : Transcendental E (algebraMap E[X] L X) := by
    rw [hτX]
    exact hτ
  exact Polynomial.absolutelyIrreducible_of_whole_monic_separable_root
    hτ' hgenL hQi (hPm.map _) hQ hQ'

end ProfiniteDomain.GenericLine

#print axioms ProfiniteDomain.GenericLine.primitive_adjoin_pair_top_of_coordinates
#print axioms ProfiniteDomain.GenericLine.genericLine_absolutelyIrreducible_of_primitive_model
