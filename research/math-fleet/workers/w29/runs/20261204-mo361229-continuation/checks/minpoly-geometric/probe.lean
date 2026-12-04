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

#print axioms Stacks.GeometricallyReduced.SeparableBaseChange.isReduced_tensorProduct_of_isSeparable
#print axioms Stacks.GeometricallyReduced.TestFields.isReduced_tensorProduct_fractionRing_mvPolynomial
#print axioms Polynomial.aeval_equivMvPolynomial_eq_zero_iff
#print axioms Polynomial.irreducible_map_equivMvPolynomial_minpoly
#print axioms Polynomial.isDomain_tensorProduct_algebraicClosure_of_separable_root
