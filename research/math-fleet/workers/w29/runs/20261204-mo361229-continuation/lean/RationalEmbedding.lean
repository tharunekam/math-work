import RationalSource

namespace ProfiniteDomain.IntegerCompletion

open OMA.S_mo_361229 ProfiniteDomain.ArithmeticInvariants ProfiniteDomain.Reducedness
open scoped TensorProduct

/-- A finite-type integer algebra with at most one point in every finite field also
has at most one homomorphism into any reduced commutative ring. -/
theorem subsingleton_ringHom_to_reduced_of_unique_finite_points (A : Type) [CommRing A]
    [Algebra.FiniteType ℤ A]
    (unique : ∀ (K : Type) [Field K] [Finite K], Subsingleton (A →+* K))
    (B : Type*) [CommRing B] [IsReduced B] : Subsingleton (A →+* B) := by
  let T := A ⊗[ℤ] A
  let tFG : Algebra.FiniteType ℤ T := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType ℤ A) (inferInstance : Algebra.FiniteType A T)
  let : IsJacobsonRing ℤ := ProfiniteDomain.Arithmetic.int_isJacobsonRing
  let : IsJacobsonRing T := isJacobsonRing_of_finiteType (A := ℤ) (B := T)
  constructor
  intro f g
  apply RingHom.ext
  intro x
  let d : T := x ⊗ₜ[ℤ] (1 : A) - (1 : A) ⊗ₜ[ℤ] x
  have h : d ∈ (⊥ : Ideal T).jacobson := by
    apply Ideal.mem_sInf.mpr
    rintro I ⟨_, hi⟩
    let m : MaximalSpectrum T := ⟨I, hi⟩
    letI : I.IsMaximal := hi
    letI := Ideal.Quotient.field I
    have hfg : @Algebra.FiniteType ℤ T _ _ (Ring.toIntAlgebra T) :=
      (congrArg (fun a : Algebra ℤ T => @Algebra.FiniteType ℤ T _ _ a)
        (Subsingleton.elim _ (Ring.toIntAlgebra T))).mp tFG
    letI : Finite (T ⧸ I) := @ProfiniteDomain.Arithmetic.finite_closed_residue T _ hfg m
    let q := Ideal.Quotient.mk I
    let l : A →+* T ⧸ I := q.comp Algebra.TensorProduct.includeLeftRingHom
    let r : A →+* T ⧸ I := q.comp (Algebra.TensorProduct.includeRight :
      A →ₐ[ℤ] A ⊗[ℤ] A).toRingHom
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (x ⊗ₜ[ℤ] 1 - 1 ⊗ₜ[ℤ] x) = 0
    rw [map_sub, sub_eq_zero]
    exact RingHom.congr_fun ((unique (T ⧸ I)).elim l r) x
  rw [← Ideal.radical_eq_jacobson] at h
  obtain ⟨n, hn⟩ := h
  have nil : IsNilpotent d := ⟨n, hn⟩
  let eval : T →ₐ[ℤ] B := Algebra.TensorProduct.lift f.toIntAlgHom g.toIntAlgHom
    (fun a b => Commute.all _ _)
  have he := (nil.map eval).eq_zero
  have eval_tmul (u v : A) : eval (u ⊗ₜ[ℤ] v) = f u * g v := rfl
  change eval (x ⊗ₜ[ℤ] 1 - 1 ⊗ₜ[ℤ] x) = 0 at he
  simpa only [map_sub, eval_tmul, map_one, mul_one, one_mul, sub_eq_zero] using he

/-- If a characteristic-zero finite-type integer domain has at most one point in
every finite field, its fraction field is the rational field. -/
theorem fractionRing_rat_equiv_of_unique_finite_points (A : Type) [CommRing A]
    [Algebra.FiniteType ℤ A] [IsDomain A] [CharZero A]
    (unique : ∀ (K : Type) [Field K] [Finite K], Subsingleton (A →+* K)) :
    Nonempty (FractionRing A ≃+* ℚ) := by
  classical
  let K := FractionRing A
  let L := AlgebraicClosure K
  letI : Nonempty (K →+* L) := ⟨algebraMap K L⟩
  letI : IsPurelyInseparable ℚ K := IsPurelyInseparable.of_injective_comp_algebraMap ℚ K L
    (fun f g _ => IsFractionRing.ringHom_ext (A := A) fun x =>
      RingHom.congr_fun ((subsingleton_ringHom_to_reduced_of_unique_finite_points A unique L).elim
        (f.comp (algebraMap A K)) (g.comp (algebraMap A K))) x)
  have hs : Function.Surjective (algebraMap ℚ K) :=
    IsPurelyInseparable.surjective_algebraMap_of_isSeparable ℚ K
  exact ⟨(RingEquiv.ofBijective (algebraMap ℚ K) ⟨(algebraMap ℚ K).injective, hs⟩).symm⟩

/-- A completion mate of a finite-type subring of the rationals itself embeds in the rationals. -/
theorem rational_source_embedding_transfer (R S : Type) [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
    (ι : R →+* ℚ) (hi : Function.Injective ι)
    (e : profCompl R ≃+* profCompl S) : ∃ j : S →+* ℚ, Function.Injective j := by
  letI : IsDomain S := rational_source_domain_transfer R S ι hi e
  letI : CharZero S := ⟨fun m n h => by
    have hS : ((m : ℤ) : S) = ((n : ℤ) : S) := by simpa only [Int.cast_natCast] using h
    have hR := (intCast_eq_iff e (m : ℤ) (n : ℤ)).mpr hS
    exact Nat.cast_injective (R := ℚ) (by simpa only [map_intCast, Int.cast_natCast, map_natCast] using congrArg ι hR)⟩
  have unique (K : Type) [Field K] [Finite K] : Subsingleton (S →+* K) := by
    obtain ⟨g⟩ := finiteFieldPoints_equiv e K
    exact ⟨fun f h => g.symm.injective ((subsingleton_ringHom_of_rat_embedding ι hi).elim _ _)⟩
  obtain ⟨h⟩ := fractionRing_rat_equiv_of_unique_finite_points S unique
  exact ⟨h.toRingHom.comp (algebraMap S (FractionRing S)),
    h.injective.comp (IsFractionRing.injective S (FractionRing S))⟩

end ProfiniteDomain.IntegerCompletion
