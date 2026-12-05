import W29AffinePoints

open scoped TensorProduct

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

namespace ProfiniteDomain.Spreading

open scoped nonZeroDivisors

section CanonicalMap

variable (A K : Type*) [CommRing A] [IsDomain A] [Field K]
variable [Algebra A K] [IsFractionRing A K]

/-- The canonical embedding of a nonempty principal open into the fraction field. -/
noncomputable def awayToFraction (f : A) (hf : f ≠ 0) :
    Localization.Away f →ₐ[A] K :=
  Localization.mapToFractionRing K (Submonoid.powers f) (Localization.Away f)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf)

@[simp]
theorem awayToFraction_algebraMap (f : A) (hf : f ≠ 0) (a : A) :
    awayToFraction A K f hf (algebraMap A (Localization.Away f) a) =
      algebraMap A K a :=
  (awayToFraction A K f hf).commutes a

theorem awayToFraction_injective (f : A) (hf : f ≠ 0) :
    Function.Injective (awayToFraction A K f hf) := by
  let L := Localization.Away f
  have hL : Function.Injective (algebraMap A L) :=
    IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  apply (IsLocalization.injective_iff_map_algebraMap_eq
    (Submonoid.powers f) (awayToFraction A K f hf).toRingHom).mpr
  intro x y
  change algebraMap A L x = algebraMap A L y ↔
    awayToFraction A K f hf (algebraMap A L x) =
      awayToFraction A K f hf (algebraMap A L y)
  rw [awayToFraction_algebraMap, awayToFraction_algebraMap]
  exact hL.eq_iff.trans (IsFractionRing.injective A K).eq_iff.symm

end CanonicalMap

section FiniteTypeLift

variable (k A C K : Type*) [CommRing k] [CommRing A] [IsDomain A]
variable [CommRing C] [Field K] [Algebra k A] [Algebra k C] [Algebra k K]
variable [Algebra A K] [IsScalarTower k A K] [IsFractionRing A K]
variable [Algebra.FiniteType k C]

/-- Any finite-type algebra mapped to the fraction field descends into one nonempty
principal open of the original domain. The map commutes with the actual ambient embedding. -/
theorem exists_away_lift_of_finiteType (φ : C →ₐ[k] K) :
    ∃ (f : A) (hf : f ≠ 0), ∃ g : C →ₐ[k] Localization.Away f,
      ((awayToFraction A K f hf).restrictScalars k).comp g = φ := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := C)
  let T : Subalgebra A K := Algebra.adjoin A (φ '' (s : Set C))
  let : Algebra.FiniteType A T :=
    Algebra.FiniteType.adjoin_of_finite (s.finite_toSet.image φ)
  have htop : (⊤ : Subalgebra k C) ≤ (T.restrictScalars k).comap φ := by
    rw [← hs]
    apply Algebra.adjoin_le
    intro c hc
    change φ c ∈ T
    exact Algebra.subset_adjoin ⟨c, hc, rfl⟩
  let i : C →ₐ[k] T := φ.codRestrict (T.restrictScalars k)
    (fun c => htop (show c ∈ (⊤ : Subalgebra k C) from trivial))
  have hTK : Function.Injective (algebraMap T K) := Subtype.val_injective
  obtain ⟨f, hf, ⟨e⟩⟩ :=
    PointBounds.exists_away_equiv_of_fraction_embedding A T K hTK
  let U := Localization.Away (algebraMap A T f)
  have hu : IsUnit (T.val (algebraMap A T f)) := by
    change IsUnit (algebraMap A K f)
    apply isUnit_iff_ne_zero.mpr
    intro h
    apply hf
    apply IsFractionRing.injective A K
    simpa only [map_zero] using h
  let uK : U →ₐ[A] K :=
    IsLocalization.Away.liftAlgHom (A := A) (R := T) (S := U) (P := K)
      (f := T.val) (algebraMap A T f) hu
  have huK (t : T) : uK (algebraMap T U t) = (t : K) :=
    IsLocalization.Away.lift_eq (S := U) (g := T.val.toRingHom)
      (algebraMap A T f) hu t
  have he : uK.comp e.toAlgHom = awayToFraction A K f hf :=
    (IsLocalization.algHom_subsingleton (Submonoid.powers f)).elim _ _
  let g : C →ₐ[k] Localization.Away f :=
    (e.symm.toAlgHom.restrictScalars k).comp ((IsScalarTower.toAlgHom k T U).comp i)
  refine ⟨f, hf, g, ?_⟩
  apply AlgHom.ext
  intro c
  change awayToFraction A K f hf (e.symm (algebraMap T U (i c))) = φ c
  rw [← he]
  change uK (e (e.symm (algebraMap T U (i c)))) = φ c
  rw [e.apply_symm_apply]
  exact huK (i c)

/-- An injective ambient map gives an injective map into the same principal open. -/
theorem exists_away_lift_of_finiteType_injective (φ : C →ₐ[k] K)
    (hφ : Function.Injective φ) :
    ∃ (f : A) (hf : f ≠ 0), ∃ g : C →ₐ[k] Localization.Away f,
      Function.Injective g ∧ ((awayToFraction A K f hf).restrictScalars k).comp g = φ := by
  obtain ⟨f, hf, g, hg⟩ := exists_away_lift_of_finiteType k A C K φ
  refine ⟨f, hf, g, ?_, hg⟩
  intro c d h
  apply hφ
  rw [← DFunLike.congr_fun hg c, ← DFunLike.congr_fun hg d]
  exact congrArg (awayToFraction A K f hf) h

end FiniteTypeLift

end ProfiniteDomain.Spreading

namespace ProfiniteDomain.FiniteConstants

open scoped nonZeroDivisors TensorProduct

/-- A finite-type domain over a perfect field has a nonempty principal open containing
its full algebraic constant field. With that actual scalar structure, the open is finite
type over the constants and remains a domain over their algebraic closure. -/
theorem exists_away_over_constants
    (k A K : Type*) [Field k] [PerfectField k] [CommRing A] [IsDomain A] [Field K]
    [Algebra k A] [Algebra A K] [Algebra k K] [IsScalarTower k A K]
    [Algebra.FiniteType k A] [IsFractionRing A K] :
    ∃ (f : A) (hf : f ≠ 0), ∃ g : algebraicClosure k K →ₐ[k] Localization.Away f,
      Function.Injective g ∧
      ((Spreading.awayToFraction A K f hf).restrictScalars k).comp g =
        (algebraicClosure k K).val ∧
      (letI : Algebra (algebraicClosure k K) (Localization.Away f) :=
        g.toRingHom.toAlgebra
       IsScalarTower k (algebraicClosure k K) (Localization.Away f) ∧
       Algebra.FiniteType (algebraicClosure k K) (Localization.Away f) ∧
       IsDomain ((Localization.Away f) ⊗[algebraicClosure k K]
         AlgebraicClosure (algebraicClosure k K))) := by
  let E := algebraicClosure k K
  letI : Algebra.EssFiniteType A K :=
    Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors A)
  letI : Algebra.EssFiniteType k K := Algebra.EssFiniteType.comp k A K
  letI : Module.Finite k E := moduleFinite_algebraicClosure k K
  obtain ⟨f, hf, g, hginj, hg⟩ :=
    Spreading.exists_away_lift_of_finiteType_injective k A E K
      E.val E.val.injective
  refine ⟨f, hf, g, hginj, hg, ?_⟩
  let L := Localization.Away f
  letI : Algebra E L := g.toRingHom.toAlgebra
  letI : IsScalarTower k E L := IsScalarTower.of_algHom g
  letI : Algebra.FinitePresentation A L := IsLocalization.Away.finitePresentation f
  letI : Algebra.FiniteType k L :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k A)
      (inferInstance : Algebra.FiniteType A L)
  have hft : Algebra.FiniteType E L :=
    Algebra.FiniteType.of_restrictScalars_finiteType k E L
  let ι : L →ₐ[E] K :=
    { (Spreading.awayToFraction A K f hf).toRingHom with
      commutes' := fun x => DFunLike.congr_fun hg x }
  have hι : Function.Injective ι := Spreading.awayToFraction_injective A K f hf
  exact ⟨inferInstance, hft,
    isDomain_tensor_algebraicClosure_of_injective_constants k K L ι hι⟩

end ProfiniteDomain.FiniteConstants


set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

namespace ProfiniteDomain.ClosedPointDegree

theorem finite_algHom (k A K : Type*) [CommRing k] [CommRing A] [CommRing K]
    [Algebra k A] [Algebra k K] [Algebra.FiniteType k A] [Finite K] :
    Finite (A →ₐ[k] K) := by
  classical
  obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType k A)
  let restriction : (A →ₐ[k] K) → (Fin n → K) :=
    fun f i => f (g (MvPolynomial.X i))
  apply Finite.of_injective restriction
  intro f h he
  have hc : f.comp g = h.comp g := MvPolynomial.algHom_ext fun i =>
    congrFun he i
  apply AlgHom.ext
  intro a
  obtain ⟨p, rfl⟩ := hg a
  exact DFunLike.congr_fun hc p

end ProfiniteDomain.ClosedPointDegree

namespace ProfiniteDomain.ConstantFieldPoints

section Restriction

variable {k E A F : Type*} [CommRing k] [CommRing E] [CommRing A] [CommRing F]
    [Algebra k E] [Algebra k A] [Algebra k F]

/-- Points whose restriction to the constant algebra is the chosen embedding. -/
abbrev constantPointFiber (ι : E →ₐ[k] A) (η : E →ₐ[k] F) :=
  {f : A →ₐ[k] F // f.comp ι = η}

/-- Actual points decompose into their actual restrictions to the constant algebra. -/
def pointRestrictionEquiv (ι : E →ₐ[k] A) :
    (A →ₐ[k] F) ≃ Σ η : E →ₐ[k] F, constantPointFiber ι η :=
  (Equiv.sigmaFiberEquiv fun f : A →ₐ[k] F => f.comp ι).symm

theorem natCard_points_eq_sum_fibers (ι : E →ₐ[k] A)
    [Fintype (E →ₐ[k] F)] [Finite (A →ₐ[k] F)] :
    Nat.card (A →ₐ[k] F) =
      ∑ η : E →ₐ[k] F, Nat.card (constantPointFiber ι η) := by
  classical
  rw [Nat.card_congr (pointRestrictionEquiv ι), Nat.card_sigma]

/-- A restriction fiber is exactly the point set over the corresponding scalar structure. -/
def constantPointFiberEquiv
    [Algebra E A] [Algebra E F] [IsScalarTower k E A] [IsScalarTower k E F] :
    constantPointFiber (IsScalarTower.toAlgHom k E A) (IsScalarTower.toAlgHom k E F) ≃
      (A →ₐ[E] F) where
  toFun f :=
    { f.1.toRingHom with
      commutes' := fun x => DFunLike.congr_fun f.2 x }
  invFun g := ⟨g.restrictScalars k, by ext x; exact g.commutes x⟩
  left_inv f := by
    apply Subtype.ext
    ext x
    rfl
  right_inv g := by
    ext x
    rfl

/-- Uniform errors on all constant-embedding fibers add with their exact multiplicity. -/
theorem relative_error_le_embedding_count
    (ι : E →ₐ[k] A) [Fintype (E →ₐ[k] F)] [Finite (A →ₐ[k] F)]
    (Q ε : ℝ)
    (hfiber : ∀ η : E →ₐ[k] F,
      |(Nat.card (constantPointFiber ι η) : ℝ) / Q - 1| ≤ ε) :
    |(Nat.card (A →ₐ[k] F) : ℝ) / Q - Nat.card (E →ₐ[k] F)| ≤
      Nat.card (E →ₐ[k] F) * ε := by
  classical
  have hcard : (Nat.card (A →ₐ[k] F) : ℝ) =
      ∑ η : E →ₐ[k] F, (Nat.card (constantPointFiber ι η) : ℝ) := by
    exact_mod_cast natCard_points_eq_sum_fibers (F := F) ι
  calc
    _ = |∑ η : E →ₐ[k] F, ((Nat.card (constantPointFiber ι η) : ℝ) / Q - 1)| := by
      rw [hcard]
      simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_eq_nat_card]
    _ ≤ ∑ η : E →ₐ[k] F, |(Nat.card (constantPointFiber ι η) : ℝ) / Q - 1| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _η : E →ₐ[k] F, ε := Finset.sum_le_sum fun η _ => hfiber η
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_eq_nat_card]

end Restriction

/-- The multiplicity of constant embeddings is periodic in the extension degree. -/
theorem natCard_constantEmbeddings
    (k E F : Type*) [Field k] [Field E] [Field F]
    [Algebra k E] [Algebra k F] [Finite F] :
    Nat.card (E →ₐ[k] F) =
      if Module.finrank k E ∣ Module.finrank k F then Module.finrank k E else 0 := by
  classical
  split_ifs with h
  · exact FiniteField.natCard_algHom_of_finrank_dvd h
  · let : IsEmpty (E →ₐ[k] F) :=
      ⟨fun f => h (FiniteField.nonempty_algHom_iff_finrank_dvd.mp ⟨f⟩)⟩
    exact Nat.card_of_isEmpty

/-- An extension with the wrong degree has no points on any algebra containing the constants. -/
theorem isEmpty_points_of_finrank_not_dvd
    {k E A F : Type*} [Field k] [Field E] [CommRing A] [Field F]
    [Algebra k E] [Algebra k A] [Algebra k F] [Finite F]
    (ι : E →ₐ[k] A) (h : ¬ Module.finrank k E ∣ Module.finrank k F) :
    IsEmpty (A →ₐ[k] F) :=
  ⟨fun f => h (FiniteField.nonempty_algHom_iff_finrank_dvd.mp ⟨f.comp ι⟩)⟩

/-- The periodic leading coefficient and the exact uniform error for actual algebra points. -/
theorem relative_error_periodic_of_fiber_bounds
    {k E A F : Type*} [Field k] [Field E] [CommRing A] [Field F]
    [Algebra k E] [Algebra k A] [Algebra k F]
    [Finite E] [Finite F] [Algebra.FiniteType k A]
    (ι : E →ₐ[k] A) (Q ε : ℝ)
    (hfiber : ∀ η : E →ₐ[k] F,
      |(Nat.card (constantPointFiber ι η) : ℝ) / Q - 1| ≤ ε) :
    |(Nat.card (A →ₐ[k] F) : ℝ) / Q -
        (if Module.finrank k E ∣ Module.finrank k F
         then (Module.finrank k E : ℝ) else 0)| ≤
      (if Module.finrank k E ∣ Module.finrank k F
       then (Module.finrank k E : ℝ) else 0) * ε := by
  classical
  let : Finite (A →ₐ[k] F) := ProfiniteDomain.ClosedPointDegree.finite_algHom k A F
  have h := relative_error_le_embedding_count ι Q ε hfiber
  rw [natCard_constantEmbeddings k E F] at h
  split_ifs at h ⊢ <;> simpa using h

end ProfiniteDomain.ConstantFieldPoints

namespace ProfiniteDomain.ConstantFieldPoints

/-- A single uniform point estimate over the full constants controls every restriction
fiber, including all algebra structures on the target finite field. -/
theorem periodic_threshold_of_constant_field
    (k E A : Type) [Field k] [Field E] [CommRing A] [Finite k] [Finite E]
    [Algebra k E] [Algebra k A] [Algebra E A] [IsScalarTower k E A]
    [Algebra.FiniteType k A] (d : ℕ)
    (hgeom : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra E F] [Finite F],
      M ≤ Nat.card F → |(Nat.card (A →ₐ[E] F) : ℝ) / (Nat.card F : ℝ)^d - 1| ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra k F] [Finite F], M ≤ Nat.card F →
      |(Nat.card (A →ₐ[k] F) : ℝ) / (Nat.card F : ℝ)^d -
        (if Module.finrank k E ∣ Module.finrank k F then (Module.finrank k E : ℝ) else 0)| ≤ ε := by
  classical
  let r : ℝ := Module.finrank k E
  have hr : 0 < r := by
    dsimp only [r]
    exact_mod_cast (Module.finrank_pos (R := k) (M := E))
  let δ := ε / r
  have hδ : 0 < δ := div_pos hε hr
  obtain ⟨M, hM⟩ := hgeom δ hδ
  refine ⟨M, ?_⟩
  intro F _ _ _ hF
  let ι := IsScalarTower.toAlgHom k E A
  have fibers (η : E →ₐ[k] F) :
      |(Nat.card (constantPointFiber ι η) : ℝ) / (Nat.card F : ℝ)^d - 1| ≤ δ := by
    letI : Algebra E F := η.toRingHom.toAlgebra
    letI : IsScalarTower k E F := IsScalarTower.of_algebraMap_eq fun x => (η.commutes x).symm
    have heq : IsScalarTower.toAlgHom k E F = η := AlgHom.ext fun _ => rfl
    have hc := Nat.card_congr (constantPointFiberEquiv (k := k) (E := E) (A := A) (F := F))
    rw [heq] at hc
    simpa only [ι, hc] using hM F hF
  apply (relative_error_periodic_of_fiber_bounds ι ((Nat.card F : ℝ)^d) δ fibers).trans
  split_ifs
  · change r * (ε / r) ≤ ε
    exact le_of_eq (by field_simp)
  · simpa using hε.le

end ProfiniteDomain.ConstantFieldPoints



open scoped TensorProduct

namespace ProfiniteDomain.PointBounds

/-- A finite algebra which is a domain after geometric base change has degree one. -/
theorem finrank_one_of_geometrically_integral_finite
    (k A : Type*) [Field k] [CommRing A] [Algebra k A] [Module.Finite k A]
    [IsDomain (AlgebraicClosure k ⊗[k] A)] : Module.finrank k A = 1 := by
  rw [← Module.finrank_baseChange (R := AlgebraicClosure k)]
  apply Module.finrank_of_bijective_algebraMap
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

/-- A zero-dimensional geometrically integral affine variety is the base point,
even before extension to an algebraic closure. -/
noncomputable def zeroDimensionalGeometricPointEquiv
    (k A : Type*) [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (hdim : Ring.KrullDimLE 0 A) [IsDomain (AlgebraicClosure k ⊗[k] A)] :
    k ≃ₐ[k] A := by
  letI : Module.Finite k A := (Module.finite_iff_krullDimLE_zero k A).mpr hdim
  exact AlgEquiv.ofBijective (Algebra.ofId k A)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
      (finrank_one_of_geometrically_integral_finite k A))

/-- The point count in relative dimension zero is exactly one over every
extension field. Its normalized error is consequently zero at every size. -/
theorem natCard_points_of_geometrically_integral_dim_zero
    (k A F : Type*) [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (hdim : Ring.KrullDimLE 0 A) [IsDomain (AlgebraicClosure k ⊗[k] A)]
    [Field F] [Algebra k F] : Nat.card (A →ₐ[k] F) = 1 := by
  let e := zeroDimensionalGeometricPointEquiv k A hdim
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨fun f g => ?_⟩, ⟨(Algebra.ofId k F).comp e.symm.toAlgHom⟩⟩
  ext x
  obtain ⟨a, rfl⟩ := e.surjective x
  change f (e a) = g (e a)
  rw [show e a = algebraMap k A a by simpa using e.commutes a, f.commutes, g.commutes]

/-- Over a finite field, the count on a zero-dimensional integral affine scheme
is exactly periodic in the extension degree, including extensions with no points. -/
theorem natCard_points_of_domain_dim_zero
    (k A F : Type*) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (hdim : Ring.KrullDimLE 0 A) [Field F] [Finite F]
    [Algebra k F] : Nat.card (A →ₐ[k] F) =
      if Module.finrank k A ∣ Module.finrank k F then Module.finrank k A else 0 := by
  classical
  letI : Ring.KrullDimLE 0 A := hdim
  letI : Field A := (Ring.KrullDimLE.isField_of_isDomain (R := A)).toField
  by_cases h : Module.finrank k A ∣ Module.finrank k F
  · rw [if_pos h]
    exact FiniteField.natCard_algHom_of_finrank_dvd h
  · rw [if_neg h]
    letI : IsEmpty (A →ₐ[k] F) :=
      ⟨fun f => h (FiniteField.nonempty_algHom_iff_finrank_dvd.mp ⟨f⟩)⟩
    exact Nat.card_of_isEmpty

end ProfiniteDomain.PointBounds

namespace ProfiniteDomain.PointBounds

open scoped TensorProduct nonZeroDivisors

/-- Uniform geometric point estimates on positive-dimensional, geometrically integral
algebras imply a single positive Frobenius orbit for each integral affine algebra.
The constant extension and the dense open carrying it are constructed here. -/
theorem integral_periodic_threshold_of_geometric
    (k A : Type) [Field k] [Finite k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (d : ℕ) (hd : ringKrullDim A = d)
    (geom : ∀ (E B : Type) [Field E] [Finite E] [CommRing B] [Algebra E B]
      [Algebra.FiniteType E B] [IsDomain (B ⊗[E] AlgebraicClosure E)] (n : ℕ),
      ringKrullDim B = (n : WithBot ℕ∞) + 1 →
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra E F] [Finite F],
        M ≤ Nat.card F → |(Nat.card (B →ₐ[E] F) : ℝ) / (Nat.card F : ℝ)^(n+1) - 1| ≤ ε) :
    ∃ r : ℕ, 0 < r ∧ ∀ ε : ℝ, 0 < ε → ∃ M : ℕ,
      ∀ (F : Type) [Field F] [Algebra k F] [Finite F], M ≤ Nat.card F →
        |(Nat.card (A →ₐ[k] F) : ℝ) / (Nat.card F : ℝ)^d -
          (if r ∣ Module.finrank k F then (r : ℝ) else 0)| ≤ ε := by
  classical
  cases d with
  | zero =>
    have hle : Ring.KrullDimLE 0 A := Ring.krullDimLE_iff.mpr hd.le
    letI : Module.Finite k A := (Module.finite_iff_krullDimLE_zero k A).mpr hle
    refine ⟨Module.finrank k A, Module.finrank_pos, fun ε hε => ⟨0, ?_⟩⟩
    intro F _ _ _ _
    rw [natCard_points_of_domain_dim_zero k A F hle]
    split_ifs <;> simpa using hε.le
  | succ n =>
    let K := FractionRing A
    let E := algebraicClosure k K
    letI : Finite E := (FiniteConstants.fractionRing_constants_finite k A K).2
    obtain ⟨f, hf, g, _, _, hL⟩ := FiniteConstants.exists_away_over_constants k A K
    let L := Localization.Away f
    letI : Algebra E L := g.toRingHom.toAlgebra
    obtain ⟨htower, hft, hdom⟩ := hL
    letI : IsScalarTower k E L := htower
    letI : Algebra.FiniteType E L := hft
    letI : IsDomain (L ⊗[E] AlgebraicClosure E) := hdom
    letI : Algebra.FiniteType k L :=
      Algebra.FiniteType.trans (R := k) (S := A) (A := L) inferInstance inferInstance
    have da : ringKrullDim A = (n : WithBot ℕ∞) + 1 := by simpa using hd
    have dl : ringKrullDim L = (n : WithBot ℕ∞) + 1 :=
      (ringKrullDim_away_eq_of_affine_domain k A f hf).trans da
    let common := (IsLocalization.atOne L (Localization.Away (1 : L))).restrictScalars k
    let r := Module.finrank k E
    refine ⟨r, Module.finrank_pos, fun ε hε => ?_⟩
    apply point_threshold_of_common_principal_open f (1 : L)
      (mem_nonZeroDivisors_of_ne_zero hf) (one_mem _) n da dl common
      (fun F _ _ => if r ∣ Module.finrank k F then (r : ℝ) else 0) _ hε
    intro δ hδ
    exact ConstantFieldPoints.periodic_threshold_of_constant_field k E L (n+1)
      (geom E L n dl) hδ

end ProfiniteDomain.PointBounds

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

open Lean Elab Command in
run_cmd do
  -- The checker has just elaborated this module's original declarations. Use
  -- its private kernel environment before serializing proofs as imported data.
  let env := (← getEnv).setExporting false
  let kernel := env.checked.get
  let entries := kernel.constants.foldStage2 (fun acc n ci => acc.push (n, ci)) #[]
  let mut rows : Array Json := #[]
  for (n, ci) in entries do
    let deps := ci.getUsedConstantsAsSet.toArray.qsort Name.lt
    let relevant := deps.filter fun d => match env.getModuleIdxFor? d with
      | none => true
      | some idx => (env.allImportedModuleNames[idx.toNat]!).toString.startsWith "W29"
    let loc ← findDeclarationRanges? n
    let positions := loc.map fun r => #[r.range.pos.line, r.range.pos.column,
        r.range.endPos.line, r.range.endPos.column,
        r.selectionRange.pos.line, r.selectionRange.pos.column]
    rows := rows.push <| Json.mkObj [
      ("name", toJson n.toString), ("source", toJson positions),
      ("dependencies", toJson (relevant.map Name.toString))]
  logInfo <| "W29_DEPENDENCY_GRAPH " ++ (Json.mkObj [
    ("module", toJson env.mainModule.toString), ("rows", toJson rows)]).compress
