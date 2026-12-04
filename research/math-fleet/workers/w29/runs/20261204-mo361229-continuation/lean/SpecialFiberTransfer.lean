import PrincipalCompletion
import FrobeniusDescent
import FiniteSource

namespace ProfiniteDomain.Reducedness

open OMA.S_mo_361229 ProfiniteDomainResearch

theorem mapCompletion_diagonal {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (a : A) :
    mapCompletion f (toCompletion A a) = toCompletion B (f a) := by
  apply Subtype.ext
  funext J
  rfl

/-- A finite-type algebra's diagonal embedding reflects divisibility by any integer. -/
theorem diagonal_dvd_int_iff (A : Type) [CommRing A] [Algebra.FiniteType ℤ A]
    (z : ℤ) (a : A) : (z : profCompl A) ∣ toCompletion A a ↔ (z : A) ∣ a := by
  let I := Ideal.span {(z : A)}
  let q := Ideal.Quotient.mk I
  constructor
  · intro h
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply @toCompletion_injective_of_finiteType (A ⧸ I) _
      (Algebra.FiniteType.of_surjective q.toIntAlgHom Ideal.Quotient.mk_surjective)
    change toCompletion (A ⧸ I) (q a) = toCompletion (A ⧸ I) 0
    rw [map_zero, ← mapCompletion_diagonal q]
    have hker : toCompletion A a ∈ RingHom.ker (mapCompletion q) := by
      rw [ker_mapCompletion_quotient_int]
      exact Ideal.mem_span_singleton.mpr h
    exact hker
  · rintro ⟨b, hb⟩
    refine ⟨toCompletion A b, ?_⟩
    rw [hb, map_mul, map_intCast]

/-- Reducedness of the principal quotient of the completion descends to the
corresponding principal quotient of the original finite-type integer algebra. -/
theorem reduced_mod_int_of_reduced_completion_mod_int (A : Type) [CommRing A]
    [Algebra.FiniteType ℤ A] (z : ℤ) [IsReduced ((profCompl A) ⧸ Ideal.span {(z : profCompl A)})] :
    IsReduced (A ⧸ Ideal.span {(z : A)}) := by
  let I := Ideal.span {(z : A)}
  let J := Ideal.span {(z : profCompl A)}
  let f := (Ideal.Quotient.mk J).comp (toCompletion A)
  have ker : RingHom.ker f = I := by
    ext a
    change Ideal.Quotient.mk J (toCompletion A a) = 0 ↔ a ∈ Ideal.span {(z : A)}
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    exact diagonal_dvd_int_iff A z a
  change IsReduced (A ⧸ I)
  rw [← ker]
  exact isReduced_of_injective f.kerLift f.kerLift_injective

/-- For every rational prime, reducedness of the special fiber of a finite-type
integer algebra passes through an abstract isomorphism of the registered completions. -/
theorem reduced_special_fiber_of_equiv {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] (e : profCompl R ≃+* profCompl S)
    (p : ℕ) [Fact p.Prime] [IsReduced (R ⧸ Ideal.span {(p : R)})] :
    IsReduced (S ⧸ Ideal.span {(p : S)}) := by
  let I := Ideal.span {(p : R)}
  let CR := profCompl R
  let CS := profCompl S
  let J := Ideal.span {(p : CR)}
  let K := Ideal.span {(p : CS)}
  have hp0 : (p : R ⧸ I) = 0 := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (p : R))
    simpa only [map_natCast] using h
  have hcompl : IsReduced (profCompl (R ⧸ I)) := by
    cases subsingleton_or_nontrivial (R ⧸ I) with
    | inl h =>
      letI : Subsingleton (R ⧸ I) := h
      constructor
      intro x _
      apply Subtype.ext
      funext J
      exact Subsingleton.elim _ _
    | inr h =>
      letI : Nontrivial (R ⧸ I) := h
      letI : CharP (R ⧸ I) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr hp0
      exact @reduced_completion_of_charP (R ⧸ I) _
        (Algebra.FiniteType.of_surjective (Ideal.Quotient.mk I).toIntAlgHom Ideal.Quotient.mk_surjective)
        inferInstance p inferInstance inferInstance
  have span_cast (T : Type) [CommRing T] :
      Ideal.span {((p : ℤ) : T)} = Ideal.span {(p : T)} :=
    congrArg (fun a : T ↦ Ideal.span {a}) (Int.cast_natCast p)
  letI : IsReduced (CR ⧸ J) := by
    have h : IsReduced (profCompl (R ⧸ Ideal.span {((p : ℤ) : R)})) :=
      (span_cast R).symm ▸ hcompl
    letI := h
    exact (congrArg (fun L : Ideal CR ↦ IsReduced (CR ⧸ L)) (span_cast CR)).mp
      (reduced_completion_mod_int_of_reduced_fiber_completion R (p : ℤ))
  let equiv : CR ⧸ J ≃+* CS ⧸ K :=
    Ideal.quotientEquiv J K e (by simp only [J, K, Ideal.map_span, Set.image_singleton, map_natCast])
  letI : IsReduced (CS ⧸ K) := isReduced_of_injective equiv.symm equiv.symm.injective
  have h : IsReduced ((profCompl S) ⧸ Ideal.span {((p : ℤ) : profCompl S)}) :=
    (span_cast CS).symm ▸ (inferInstance : IsReduced (CS ⧸ K))
  letI := h
  exact (congrArg (fun L : Ideal S ↦ IsReduced (S ⧸ L)) (span_cast S)).mp
    (reduced_mod_int_of_reduced_completion_mod_int S (p : ℤ))

end ProfiniteDomain.Reducedness
