module

public import IntegerOpenComponents
public import UniformPointBound
public import IntegralDimension
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.Localization.Algebra

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ProfiniteDomain.PointBounds

/-- Finite polynomial maps give uniform point bounds over every finite target
field; the coefficient ring need only be a commutative ring. -/
theorem finite_polynomial_map_bound_base {k A : Type*} [CommRing k] [CommRing A]
    [Algebra k A] (d : ℕ) (g : MvPolynomial (Fin d) k →ₐ[k] A) (hg : g.Finite) :
    ∃ m : ℕ, ∀ (K : Type) [Field K] [Algebra k K] [Finite K],
      Finite (A →ₐ[k] K) ∧ Nat.card (A →ₐ[k] K) ≤ m * Nat.card K ^ d := by
  classical
  let B := MvPolynomial (Fin d) k
  let : Algebra B A := g.toRingHom.toAlgebra
  let : Module.Finite B A := hg
  obtain ⟨m, t, ht⟩ := Module.Finite.exists_fin (R := B) (M := A)
  refine ⟨m, ?_⟩
  intro K _ _ _
  let := Fintype.ofFinite K
  let r : (A →ₐ[k] K) → (Fin d → K) := fun f i => f (g (MvPolynomial.X i))
  let fiber (v : Fin d → K) := {f : A →ₐ[k] K // r f = v}
  have hfiber (v : Fin d → K) : Finite (fiber v) ∧ Nat.card (fiber v) ≤ m := by
    let p : B →ₐ[k] K := MvPolynomial.aeval v
    let : Algebra B K := p.toRingHom.toAlgebra
    let lift : fiber v → (A →ₐ[B] K) := fun x =>
      { x.1.toRingHom with
        commutes' := fun b => by
          have he : x.1.comp g = p := MvPolynomial.algHom_ext fun i => by
            simpa [p, r] using congrFun x.2 i
          exact DFunLike.congr_fun he b }
    have hinj : Function.Injective lift := by
      intro x y h
      exact Subtype.ext (AlgHom.ext fun a => DFunLike.congr_fun h a)
    let : Finite (A →ₐ[B] K) := (independent_restrictions (K := K) t ht).finite
    exact ⟨Finite.of_injective lift hinj,
      (Nat.card_le_card_of_injective lift hinj).trans (pointFiber_card_le (K := K) t ht)⟩
  let (v : Fin d → K) : Finite (fiber v) := (hfiber v).1
  refine ⟨Finite.of_equiv ((v : Fin d → K) × fiber v) (Equiv.sigmaFiberEquiv r), ?_⟩
  calc
    Nat.card (A →ₐ[k] K) = Nat.card ((v : Fin d → K) × fiber v) :=
      Nat.card_congr (Equiv.sigmaFiberEquiv r).symm
    _ = ∑ v : Fin d → K, Nat.card (fiber v) := Nat.card_sigma
    _ ≤ ∑ _v : Fin d → K, m := Finset.sum_le_sum fun v _ => (hfiber v).2
    _ = m * Nat.card K ^ d := by simp [Nat.card_eq_fintype_card, Nat.mul_comm]

/-- Ring maps out of a principal localization of the integers are unique. -/
theorem integerOpen_ringHom_unique (z : ℤ) (K : Type*) [CommRing K]
    (f g : Localization.Away z →+* K) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers z)
  exact Subsingleton.elim _ _

/-- A finite polynomial cover on an integer open bounds the points of the
original ring in every finite field in which the chosen integer is nonzero. -/
theorem integer_open_polynomial_map_bound {A : Type} [CommRing A] (z : ℤ) (d : ℕ)
    (f : MvPolynomial (Fin d) (Localization.Away z) →+* Localization.Away (z : A))
    (hf : RingHom.Finite
      (A := MvPolynomial (Fin d) (Localization.Away z))
      (B := Localization.Away (z : A)) f) :
    ∃ m : ℕ, ∀ (K : Type) [Field K] [Finite K], (z : K) ≠ 0 →
      Finite (A →+* K) ∧ Nat.card (A →+* K) ≤ m * Nat.card K ^ d := by
  classical
  let C := Localization.Away z
  let T := Localization.Away (z : A)
  let D := MvPolynomial (Fin d) C
  let : Algebra C T := localizationAlgebra (Submonoid.powers z) A
  let g : D →ₐ[C] T :=
    { f with
      commutes' := fun c => DFunLike.congr_fun
        (integerOpen_ringHom_unique z T (f.comp (algebraMap C D)) (algebraMap C T)) c }
  obtain ⟨m, hm⟩ := finite_polynomial_map_bound_base d g hf
  refine ⟨m, ?_⟩
  intro K _ _ hz
  have hu : IsUnit ((Int.castRingHom K) z) := isUnit_iff_ne_zero.mpr hz
  let q : C →+* K := IsLocalization.Away.lift (S := C) (g := Int.castRingHom K) z hu
  let : Algebra C K := q.toAlgebra
  have hu' (h : A →+* K) : IsUnit (h (z : A)) := by
    rw [map_intCast]
    exact isUnit_iff_ne_zero.mpr hz
  let j (h : A →+* K) : T →+* K :=
    IsLocalization.Away.lift (S := T) (g := h) (z : A) (hu' h)
  let lift : (A →+* K) → (T →ₐ[C] K) := fun h =>
    { j h with
      commutes' := fun c => DFunLike.congr_fun
        (integerOpen_ringHom_unique z K ((j h).comp (algebraMap C T)) (algebraMap C K)) c }
  have hi : Function.Injective lift := by
    intro a b hab
    apply RingHom.ext
    intro x
    have he := DFunLike.congr_fun hab (algebraMap A T x)
    simpa [lift, j, IsLocalization.Away.lift_eq] using he
  have hpoints := hm K
  let : Finite (T →ₐ[C] K) := hpoints.1
  exact ⟨Finite.of_injective lift hi,
    (Nat.card_le_card_of_injective lift hi).trans hpoints.2⟩

/-- For an affine characteristic-zero domain, a single constant and exponent
bound all finite-field point counts away from finitely many rational primes. -/
theorem finite_type_integer_point_bound (A : Type) [CommRing A] [IsDomain A]
    [CharZero A] [Algebra.FiniteType ℤ A] :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ d m : ℕ,
      ∀ (K : Type) [Field K] [Finite K], (z : K) ≠ 0 →
        Finite (A →+* K) ∧ Nat.card (A →+* K) ≤ m * Nat.card K ^ d := by
  obtain ⟨z, hz, d, f, _, hf⟩ := Components.exists_integer_open_finite_normalization A
  obtain ⟨m, hm⟩ := integer_open_polynomial_map_bound z d f hf
  exact ⟨z, hz, d, m, hm⟩


/-- The principal open of the integers has Krull dimension one. -/
theorem integerOpen_ringKrullDim (z : ℤ) (hz : z ≠ 0) :
    ringKrullDim (Localization.Away z) = 1 := by
  let C := Localization.Away z
  let : IsDomain C := IsLocalization.isDomain_of_le_nonZeroDivisors C
    (powers_le_nonZeroDivisors_of_noZeroDivisors hz)
  apply le_antisymm
  · apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
    intro P hP
    let : P.IsMaximal := hP
    simpa only [Components.height_maximal_integer_away z hz P, WithBot.coe_one] using
      (le_refl (1 : WithBot ℕ∞))
  · obtain ⟨P, hP, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal C) bot_ne_top
    let : P.IsMaximal := hP
    simpa only [Components.height_maximal_integer_away z hz P, WithBot.coe_one] using
      (Ideal.height_le_ringKrullDim_of_ne_top hP.ne_top)

/-- The normalization exponent is exactly one less than the absolute
Krull dimension of an arithmetic integer open. -/
theorem integer_open_polynomial_dimension (z : ℤ) (hz : z ≠ 0) (d : ℕ)
    (T : Type) [CommRing T]
    [Algebra (MvPolynomial (Fin d) (Localization.Away z)) T]
    [Algebra.IsIntegral (MvPolynomial (Fin d) (Localization.Away z)) T]
    (hinj : Function.Injective
      (algebraMap (MvPolynomial (Fin d) (Localization.Away z)) T)) :
    ringKrullDim T = (d + 1 : ℕ) := by
  let C := Localization.Away z
  let : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing ℤ C
  have hC : ringKrullDim C = 1 := integerOpen_ringKrullDim z hz
  refine (ringKrullDim_eq_of_injective_integral
    (MvPolynomial (Fin d) C) T hinj).trans ?_
  simp only [MvPolynomial.ringKrullDim_of_isNoetherianRing,
    hC, Nat.card_fin, Nat.cast_add, Nat.cast_one, add_comm]

/-- The arithmetic point bound uses the actual dimension of the integer open:
the exponent is its absolute dimension minus one. -/
theorem intrinsic_integer_point_bound (A : Type) [CommRing A] [IsDomain A]
    [CharZero A] [Algebra.FiniteType ℤ A] :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ d m : ℕ,
      ringKrullDim (Localization.Away (z : A)) = (d + 1 : ℕ) ∧
      ∀ (K : Type) [Field K] [Finite K], (z : K) ≠ 0 →
        Finite (A →+* K) ∧ Nat.card (A →+* K) ≤ m * Nat.card K ^ d := by
  obtain ⟨z, hz, d, f, hi, hf⟩ := Components.exists_integer_open_finite_normalization A
  obtain ⟨m, hm⟩ := integer_open_polynomial_map_bound z d f hf
  let D := MvPolynomial (Fin d) (Localization.Away z)
  let T := Localization.Away (z : A)
  let : Algebra D T := f.toAlgebra
  let : Module.Finite D T := hf
  exact ⟨z, hz, d, m, integer_open_polynomial_dimension z hz d T hi, hm⟩


/-- The actual integer open has a uniform point bound over all finite fields.
At the excluded characteristics the point set is empty. -/
theorem integer_open_all_field_point_bound {A : Type} [CommRing A] (z : ℤ) (d : ℕ)
    (f : MvPolynomial (Fin d) (Localization.Away z) →+* Localization.Away (z : A))
    (hf : RingHom.Finite
      (A := MvPolynomial (Fin d) (Localization.Away z))
      (B := Localization.Away (z : A)) f) :
    ∃ m : ℕ, ∀ (K : Type) [Field K] [Finite K],
      Finite (Localization.Away (z : A) →+* K) ∧
        Nat.card (Localization.Away (z : A) →+* K) ≤ m * Nat.card K ^ d := by
  obtain ⟨m, hm⟩ := integer_open_polynomial_map_bound z d f hf
  refine ⟨m, ?_⟩
  intro K _ _
  let T := Localization.Away (z : A)
  by_cases hz : (z : K) ≠ 0
  · have hA := hm K hz
    let : Finite (A →+* K) := hA.1
    let restrict : (T →+* K) → (A →+* K) := fun h => h.comp (algebraMap A T)
    have hi : Function.Injective restrict := by
      intro u v huv
      apply IsLocalization.ringHom_ext (Submonoid.powers (z : A))
      exact huv
    exact ⟨Finite.of_injective restrict hi,
      (Nat.card_le_card_of_injective restrict hi).trans hA.2⟩
  · have hz0 : (z : K) = 0 := not_ne_iff.mp hz
    let : IsEmpty (T →+* K) := ⟨fun h => by
      have hu := (IsLocalization.Away.algebraMap_isUnit (S := T) (z : A)).map h
      apply hu.ne_zero
      simp [hz0]⟩
    exact ⟨inferInstance, by simp⟩

/-- The point bound on a normalized integer open is uniform in all finite
fields and has exponent exactly one less than its absolute dimension. -/
theorem intrinsic_integer_open_point_bound (A : Type) [CommRing A] [IsDomain A]
    [CharZero A] [Algebra.FiniteType ℤ A] :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ d m : ℕ,
      ringKrullDim (Localization.Away (z : A)) = (d + 1 : ℕ) ∧
      ∀ (K : Type) [Field K] [Finite K],
        Finite (Localization.Away (z : A) →+* K) ∧
          Nat.card (Localization.Away (z : A) →+* K) ≤ m * Nat.card K ^ d := by
  obtain ⟨z, hz, d, f, hi, hf⟩ := Components.exists_integer_open_finite_normalization A
  obtain ⟨m, hm⟩ := integer_open_all_field_point_bound z d f hf
  let D := MvPolynomial (Fin d) (Localization.Away z)
  let T := Localization.Away (z : A)
  let : Algebra D T := f.toAlgebra
  let : Module.Finite D T := hf
  exact ⟨z, hz, d, m, integer_open_polynomial_dimension z hz d T hi, hm⟩

end ProfiniteDomain.PointBounds
