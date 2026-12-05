import W29PeriodicPoints

namespace ProfiniteDomain.Components

variable {A : Type*} [CommRing A]

/-- A product of witnesses lies in every ideal on the list while avoiding the prime. -/
private theorem exists_separator (P : Ideal A) (hp : P.IsPrime)
    (T : Finset (Ideal A)) (hT : ∀ Q ∈ T, ¬ Q ≤ P) :
    ∃ a : A, a ∉ P ∧ ∀ Q ∈ T, a ∈ Q := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simp⟩
  | @insert Q T hQT ih =>
    have hQP := hT Q (Finset.mem_insert_self Q T)
    have hex : ∃ x : A, x ∈ Q ∧ x ∉ P := by
      by_contra! h
      exact hQP (fun x hx => h x hx)
    obtain ⟨x, hxQ, hxP⟩ := hex
    obtain ⟨y, hyP, hy⟩ := ih (fun J hJ => hT J (Finset.mem_insert_of_mem hJ))
    refine ⟨x * y, fun h => (hp.mem_or_mem h).elim hxP hyP, ?_⟩
    intro J hJ
    rcases Finset.mem_insert.mp hJ with rfl | hJ
    · exact J.mul_mem_right y hxQ
    · exact J.mul_mem_left x (hy J hJ)

/-- Every basic open meeting a given irreducible component contains a closed point
of that component which belongs to no other irreducible component. -/
theorem exists_closedPoint_on_only_component [IsNoetherianRing A] [IsJacobsonRing A]
    (P : minimalPrimes A) (f : A) (hf : f ∉ P.1) :
    ∃ m : MaximalSpectrum A, P.1 ≤ m.1 ∧ f ∉ m.1 ∧
      ∀ Q : minimalPrimes A, Q.1 ≤ m.1 → Q = P := by
  classical
  have hp : P.1.IsPrime := P.property.1.1
  let others := (minimalPrimes.finite_of_isNoetherianRing A).toFinset.erase P.1
  have hothers : ∀ Q ∈ others, ¬ Q ≤ P.1 := by
    intro Q hQ hle
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hQ
    have hmin : Q ∈ minimalPrimes A := by simpa using hmem
    exact hne (le_antisymm hle (P.property.2 ⟨hmin.1.1, bot_le⟩ hle))
  obtain ⟨a, haP, ha⟩ := exists_separator P.1 hp others hothers
  have haf : a * f ∉ P.1 := fun h => (hp.mem_or_mem h).elim haP hf
  obtain ⟨M, hPM, hM, hafM⟩ : ∃ M : Ideal A, P.1 ≤ M ∧ M.IsMaximal ∧ a * f ∉ M := by
    by_contra! h
    apply haf
    rw [← isJacobsonRing_iff_prime_eq.mp (inferInstance : IsJacobsonRing A) P.1 hp]
    exact Ideal.mem_sInf.mpr fun J hJ => h J hJ.1 hJ.2
  refine ⟨⟨M, hM⟩, hPM, fun h => hafM (M.mul_mem_left a h), ?_⟩
  intro Q hQM
  apply Subtype.ext
  by_contra hne
  have hmem : Q.1 ∈ others := by
    apply Finset.mem_erase.mpr
    exact ⟨hne, by simp⟩
  exact hafM (M.mul_mem_right f (hQM (ha Q.1 hmem)))

/-- At a closed point private to a component, the entire interval of primes
below the maximal ideal belongs to that component. This identifies the prime
chains available for computing the local dimension on the component. -/
theorem le_every_prime_below_private_closedPoint
    (P : minimalPrimes A) (m : MaximalSpectrum A)
    (hprivate : ∀ Q : minimalPrimes A, Q.1 ≤ m.1 → Q = P)
    (J : Ideal A) (hJ : J.IsPrime) (hJm : J ≤ m.1) : P.1 ≤ J := by
  let : J.IsPrime := hJ
  obtain ⟨Q, hQ, hQJ⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A)) (J := J) bot_le
  have heq := hprivate ⟨Q, hQ⟩ (hQJ.trans hJm)
  exact (congrArg Subtype.val heq) ▸ hQJ

end ProfiniteDomain.Components




namespace ProfiniteDomain.Components

variable {A : Type*} [CommRing A]

/-- The point of a closed affine subscheme determined by an ambient prime
containing the defining ideal. -/
def quotientPoint (I : Ideal A) (q : PrimeSpectrum A) (hIq : I ≤ q.asIdeal) :
    PrimeSpectrum (A ⧸ I) :=
  ⟨q.asIdeal.map (Ideal.Quotient.mk I), Ideal.isPrime_map_quotientMk_of_isPrime hIq⟩

set_option maxHeartbeats 1200000 in
/-- If every prime below a point contains I, quotienting by I preserves its
entire interval of generalizations, including its specialization order. -/
def quotientPrimeInterval (I : Ideal A) (m : PrimeSpectrum A)
    (h : ∀ q : PrimeSpectrum A, q ≤ m → I ≤ q.asIdeal) :
    Set.Iic m ≃o Set.Iic (quotientPoint I m (h m le_rfl)) where
  toFun q := ⟨quotientPoint I q.1 (h q.1 q.2), Ideal.map_mono q.2⟩
  invFun q := by
    let mk := Ideal.Quotient.mk I
    refine ⟨⟨q.1.asIdeal.comap mk, Ideal.comap_isPrime mk q.1.asIdeal⟩, ?_⟩
    have hle : q.1.asIdeal.comap mk ≤ (m.asIdeal.map mk).comap mk :=
      Ideal.comap_mono q.2
    exact hle.trans_eq (Ideal.comap_map_mk (h m le_rfl))
  left_inv q := by
    apply Subtype.ext
    apply PrimeSpectrum.ext_iff.mpr
    change (q.1.asIdeal.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = q.1.asIdeal
    exact Ideal.comap_map_mk (h q.1 q.2)
  right_inv q := by
    apply Subtype.ext
    apply PrimeSpectrum.ext_iff.mpr
    change (q.1.asIdeal.comap (Ideal.Quotient.mk I)).map (Ideal.Quotient.mk I) = q.1.asIdeal
    exact Ideal.map_comap_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective q.1.asIdeal
  map_rel_iff' := by
    intro q r
    change q.1.asIdeal.map (Ideal.Quotient.mk I) ≤ r.1.asIdeal.map (Ideal.Quotient.mk I) ↔
      q.1.asIdeal ≤ r.1.asIdeal
    rw [Ideal.map_le_iff_le_comap, Ideal.comap_map_mk (h r.1 r.2)]

/-- The ambient local ring and the local ring of the closed subscheme have
equal Krull dimension under the interval hypothesis. -/
theorem localDimension_eq_quotient (I : Ideal A) (m : PrimeSpectrum A)
    (h : ∀ q : PrimeSpectrum A, q ≤ m → I ≤ q.asIdeal) :
    ringKrullDim (Localization.AtPrime m.asIdeal) =
      ringKrullDim (Localization.AtPrime (quotientPoint I m (h m le_rfl)).asIdeal) := by
  let q := quotientPoint I m (h m le_rfl)
  let ambient := IsLocalization.AtPrime.primeSpectrumOrderIso
    (Localization.AtPrime m.asIdeal) m.asIdeal
  let component := IsLocalization.AtPrime.primeSpectrumOrderIso
    (Localization.AtPrime q.asIdeal) q.asIdeal
  exact Order.krullDim_eq_of_orderIso ((ambient.trans (quotientPrimeInterval I m h)).trans component.symm)

/-- Each irreducible component has closed points in every basic open meeting
it at which its own local dimension equals the ambient local dimension. -/
theorem exists_closedPoint_with_component_dimension [IsNoetherianRing A] [IsJacobsonRing A]
    (P : minimalPrimes A) (f : A) (hf : f ∉ P.1) :
    ∃ (m : MaximalSpectrum A) (hPm : P.1 ≤ m.asIdeal), f ∉ m.asIdeal ∧
      ringKrullDim (Localization.AtPrime m.toPrimeSpectrum.asIdeal) =
        ringKrullDim (Localization.AtPrime (quotientPoint P.1 m.toPrimeSpectrum hPm).asIdeal) := by
  obtain ⟨m, hPm, hfm, hprivate⟩ := exists_closedPoint_on_only_component P f hf
  refine ⟨m, hPm, hfm, localDimension_eq_quotient P.1 m.toPrimeSpectrum ?_⟩
  intro q hqm
  exact le_every_prime_below_private_closedPoint P m hprivate q.asIdeal q.isPrime hqm

end ProfiniteDomain.Components




namespace ProfiniteDomain.Components

open IsLocalRing

/-- A system of at most `n` parameters, expressed solely in the local ring. -/
def ParameterCover (A : Type*) [CommRing A] [IsLocalRing A] (n : ℕ) : Prop :=
  ∃ s : Finset A, s.card ≤ n ∧ Ideal.span (s : Set A) ≤ maximalIdeal A ∧
    ∃ k : ℕ, maximalIdeal A ^ k ≤ Ideal.span (s : Set A)

/-- The least number of generators in these covers computes local dimension. -/
theorem parameterCover_iff_height_le (A : Type*) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (n : ℕ) : ParameterCover A n ↔ (maximalIdeal A).height ≤ n := by
  constructor
  · rintro ⟨s, hcard, hproper, k, hpower⟩
    have hmin : maximalIdeal A ∈ (Ideal.span (s : Set A)).minimalPrimes := by
      refine ⟨⟨inferInstance, hproper⟩, ?_⟩
      intro J hJ _
      let : J.IsPrime := hJ.1
      exact Ideal.IsPrime.le_of_pow_le (hpower.trans hJ.2)
    exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin).trans (by exact_mod_cast hcard)
  · intro h
    obtain ⟨s, hmin, hcard⟩ :=
      (maximalIdeal A).exists_finset_card_eq_height_of_isNoetherianRing
    have hrad : maximalIdeal A ≤ (Ideal.span (s : Set A)).radical := by
      rw [Ideal.radical_eq_sInf]
      refine le_sInf fun J hJ => ?_
      exact hmin.2 ⟨hJ.2, hJ.1⟩ (le_maximalIdeal hJ.2.ne_top)
    obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad
      (IsNoetherian.noetherian (maximalIdeal A))
    refine ⟨s, ?_, hmin.le, k, hk⟩
    exact_mod_cast hcard.trans_le h

/-- Extending the maximal ideal carries every parameter cover forward. -/
theorem ParameterCover.map {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (f : A →+* B) (hm : (maximalIdeal A).map f = maximalIdeal B) {n : ℕ}
    (h : ParameterCover A n) : ParameterCover B n := by
  classical
  obtain ⟨s, hs, hsm, k, hk⟩ := h
  refine ⟨s.image f, Finset.card_image_le.trans hs, ?_, k, ?_⟩
  · simpa only [← hm, Finset.coe_image, ← Ideal.map_span] using Ideal.map_mono (f := f) hsm
  · simpa only [← hm, Finset.coe_image, ← Ideal.map_span, ← Ideal.map_pow] using
      Ideal.map_mono (f := f) hk

/-- Evaluation on each infinitesimal quotient and Nakayama lift parameter covers
back to the original noetherian local ring. The auxiliary local ring may be arbitrary. -/
theorem ParameterCover.descend {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A]
    (f : A →+* B) (hm : (maximalIdeal A).map f = maximalIdeal B)
    (truncation : ∀ k : ℕ, ∃ g : B →+* A ⧸ maximalIdeal A ^ k,
      g.comp f = Ideal.Quotient.mk (maximalIdeal A ^ k)) {n : ℕ} (h : ParameterCover B n) :
    ParameterCover A n := by
  classical
  obtain ⟨s, hcard, hproper, k, hpow⟩ := h
  let m := maximalIdeal A
  let mk := Ideal.Quotient.mk (m ^ (k + 1))
  obtain ⟨g, hg⟩ := truncation (k + 1)
  choose lift hlift using fun b : B => (Ideal.Quotient.mk_surjective (I := m ^ (k+1)) (g b))
  let t := s.image lift
  let I := Ideal.span (t : Set A)
  have hI : I.map mk = (Ideal.span (s : Set B)).map g := by
    change (Ideal.span ((s.image lift : Finset A) : Set A)).map mk = _
    rw [Ideal.map_span, Ideal.map_span, Finset.coe_image, Set.image_image]
    exact congrArg (fun v : B → A ⧸ m ^ (k + 1) => Ideal.span (v '' (s : Set B))) (funext hlift)
  have hm' : (maximalIdeal B).map g = m.map mk := by rw [← hm, Ideal.map_map, hg]
  have hIm : I ≤ m := by
    have himage : I.map mk ≤ m.map mk := by rw [hI, ← hm']; exact Ideal.map_mono hproper
    have hle := Ideal.map_le_iff_le_comap.mp himage
    exact hle.trans_eq (Ideal.comap_map_mk (Ideal.pow_le_self (Nat.succ_ne_zero k)))
  have hpow' : (m ^ k).map mk ≤ I.map mk := by
    rw [Ideal.map_pow, ← hm', hI, ← Ideal.map_pow]
    exact Ideal.map_mono hpow
  have hlifted : m ^ k ≤ I ⊔ m ^ (k+1) := by
    have hh := Ideal.map_le_iff_le_comap.mp hpow'
    rw [Ideal.comap_map_of_surjective' mk Ideal.Quotient.mk_surjective I] at hh
    simpa only [mk, Ideal.mk_ker] using hh
  have hfinal : m ^ k ≤ I :=
    Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian (m ^ k))
      (maximalIdeal_le_jacobson (⊥ : Ideal A)) (by simpa only [m, Ideal.smul_eq_mul, pow_succ'] using hlifted)
  exact ⟨t, Finset.card_image_le.trans hcard, hIm, k, hfinal⟩

end ProfiniteDomain.Components




namespace ProfiniteDomain.Components

open IsLocalRing

/-- Parameter covers in a noetherian local ring and in its completion have the
same possible sizes. Only the finite quotients and Nakayama are used. -/
theorem parameterCover_adicCompletion_iff (A : Type*) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (n : ℕ) :
    ParameterCover (AdicCompletion (maximalIdeal A) A) n ↔ ParameterCover A n := by
  let f := algebraMap A (AdicCompletion (maximalIdeal A) A)
  have hm : (maximalIdeal A).map f = maximalIdeal (AdicCompletion (maximalIdeal A) A) :=
    AdicCompletion.maximalIdeal_eq_map.symm
  constructor
  · apply ParameterCover.descend f hm
    intro k
    refine ⟨(AdicCompletion.evalₐ (maximalIdeal A) k).toRingHom, ?_⟩
    ext x
    exact (AdicCompletion.evalₐ (maximalIdeal A) k).commutes x
  · exact ParameterCover.map f hm

private theorem height_le_of_completionEquiv (C D : Type*) [CommRing C] [CommRing D] [IsLocalRing C] [IsLocalRing D]
    [IsNoetherianRing C] [IsNoetherianRing D]
    (g : AdicCompletion (maximalIdeal C) C ≃+* AdicCompletion (maximalIdeal D) D) :
    (maximalIdeal D).height ≤ (maximalIdeal C).height := by
  let n := (maximalIdeal C).height.toNat
  have hn : (n : ℕ∞) = (maximalIdeal C).height :=
    ENat.natCast_toNat_eq_self.mpr (Ideal.height_ne_top Ideal.IsPrime.ne_top')
  rw [← hn, ← parameterCover_iff_height_le]
  apply (parameterCover_adicCompletion_iff D n).mp
  apply ParameterCover.map g.toRingHom
  · exact eq_maximalIdeal (Ideal.map_isMaximal_of_equiv g)
  · apply (parameterCover_adicCompletion_iff C n).mpr
    exact (parameterCover_iff_height_le C n).mpr hn.ge

/-- An isomorphism of completions of noetherian local rings preserves the
Krull dimensions of the original rings. -/
theorem localDimension_eq_of_completionEquiv (A B : Type*) [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    (e : AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal B) B) :
    ringKrullDim A = ringKrullDim B := by
  have h : (maximalIdeal A).height = (maximalIdeal B).height :=
    le_antisymm (height_le_of_completionEquiv B A e.symm) (height_le_of_completionEquiv A B e)
  rw [← maximalIdeal_height_eq_ringKrullDim (R := A), ← maximalIdeal_height_eq_ringKrullDim (R := B), h]

end ProfiniteDomain.Components




namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

variable {R S : Type} [CommRing R] [CommRing S] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]

/-- Abstract profinite completion determines the dimensions of the local rings
at corresponding closed points of a finitely generated integer algebra. -/
theorem exists_matching_localDimensions (e : profCompl R ≃+* profCompl S) :
    ∃ σ : MaximalSpectrum R ≃ MaximalSpectrum S,
      ∀ r : MaximalSpectrum R, ringKrullDim (Stalk r) = ringKrullDim (Stalk (σ r)) := by
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  obtain ⟨σ, hσ⟩ := exists_closedPointMatching e
  refine ⟨σ, fun r => ?_⟩
  obtain ⟨g⟩ := (hσ r).1
  exact Components.localDimension_eq_of_completionEquiv (Stalk r) (Stalk (σ r)) g

private theorem globalDimension_le_of_matching {A B : Type} [CommRing A] [CommRing B]
    (σ : MaximalSpectrum A → MaximalSpectrum B)
    (h : ∀ r, ringKrullDim (Stalk r) = ringKrullDim (Stalk (σ r))) :
    ringKrullDim A ≤ ringKrullDim B := by
  apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
  intro M hm
  let r : MaximalSpectrum A := ⟨M, hm⟩
  let : M.IsPrime := hm.isPrime
  calc
    (M.height : WithBot ℕ∞) = ringKrullDim (Stalk r) :=
      (IsLocalization.AtPrime.ringKrullDim_eq_height M (Stalk r)).symm
    _ = ringKrullDim (Stalk (σ r)) := h r
    _ = (σ r).asIdeal.height := IsLocalization.AtPrime.ringKrullDim_eq_height _ _
    _ ≤ ringKrullDim B := Ideal.height_le_ringKrullDim_of_ne_top (σ r).isMaximal.ne_top

/-- The global Krull dimension is determined by the abstract profinite completion. -/
theorem globalDimension_eq_of_profiniteEquiv (e : profCompl R ≃+* profCompl S) :
    ringKrullDim R = ringKrullDim S := by
  obtain ⟨σ, h⟩ := exists_matching_localDimensions e
  refine le_antisymm (globalDimension_le_of_matching σ h) (globalDimension_le_of_matching σ.symm ?_)
  intro s
  obtain ⟨r, rfl⟩ := σ.surjective s
  rw [Equiv.symm_apply_apply]
  exact (h r).symm

/-- Uniform dimension at source closed points suffices for target component
equidimensionality. The private closed point gives the lower bound, and the
algebraically recovered global dimension gives the upper bound. -/
theorem componentDimension_eq_of_sourceClosedDimensions (e : profCompl R ≃+* profCompl S)
    (hd : ∀ r : MaximalSpectrum R, ringKrullDim (Stalk r) = ringKrullDim R)
    (P : minimalPrimes S) : ringKrullDim (S ⧸ P.1) = ringKrullDim R := by
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  let : IsJacobsonRing ℤ := Arithmetic.int_isJacobsonRing
  let : IsJacobsonRing S := isJacobsonRing_of_finiteType (A := ℤ) (B := S)
  refine le_antisymm ((ringKrullDim_quotient_le P.1).trans_eq (globalDimension_eq_of_profiniteEquiv e).symm) ?_
  have h1 : (1 : S) ∉ P.1 := fun h => P.property.1.1.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  obtain ⟨s, hPs, _, heq⟩ := Components.exists_closedPoint_with_component_dimension P 1 h1
  obtain ⟨σ, hσ⟩ := exists_matching_localDimensions e
  obtain ⟨r, rfl⟩ := σ.surjective s
  let q := Components.quotientPoint P.1 (σ r).toPrimeSpectrum hPs
  calc
    ringKrullDim R = ringKrullDim (Stalk r) := (hd r).symm
    _ = ringKrullDim (Stalk (σ r)) := hσ r
    _ = ringKrullDim (Localization.AtPrime q.asIdeal) := heq
    _ = q.asIdeal.height := IsLocalization.AtPrime.ringKrullDim_eq_height _ _
    _ ≤ ringKrullDim (S ⧸ P.1) := Ideal.height_le_ringKrullDim_of_ne_top q.isPrime.ne_top

end ProfiniteDomain.Decomposition





namespace ProfiniteDomain.Reducedness

open OMA.S_mo_361229 ProfiniteDomain.Decomposition

variable (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]

/-- The map from a finite-type integer algebra to its closed-point completions is faithful. -/
noncomputable def stalkMap : R →+* ∀ m : MaximalSpectrum R, Completed m :=
  RingHom.pi fun m ↦ (algebraMap (Stalk m) (Completed m)).comp (algebraMap R (Stalk m))

theorem stalkMap_injective : Function.Injective (stalkMap R) := by
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  intro x y h
  apply MaximalSpectrum.toPiLocalization_injective R
  funext m
  apply AdicCompletion.of_injective (maximal m) (Stalk m)
  exact congrFun h m

/-- An embedding into the precise completion appearing in the registered statement. -/
noncomputable def faithfulCompletionMap : R →+* profCompl R :=
  (finiteTypeProfiniteEquiv R).symm.toRingHom.comp (stalkMap R)

theorem faithfulCompletionMap_injective : Function.Injective (faithfulCompletionMap R) :=
  (finiteTypeProfiniteEquiv R).symm.injective.comp (stalkMap_injective R)

variable {R} {S : Type} [CommRing S] [Algebra.FiniteType ℤ S]

/-- A finite-type completion remembers each equation between integer constants. -/
theorem intCast_eq_iff (e : profCompl R ≃+* profCompl S) (i j : ℤ) :
    (i : R) = j ↔ (i : S) = j := by
  constructor
  · intro h
    apply faithfulCompletionMap_injective S
    simpa only [map_intCast] using congrArg (fun x : R ↦ e (faithfulCompletionMap R x)) h
  · intro h
    apply faithfulCompletionMap_injective R
    simpa only [map_intCast] using congrArg (fun x : S ↦ e.symm (faithfulCompletionMap S x)) h

/-- A nonzero integer in a source domain acts regularly on each of its completed stalks,
by localization and flatness of Noetherian completion. -/
theorem completed_int_mul_injective [IsDomain R] (m : MaximalSpectrum R) (z : ℤ) (hz : (z : R) ≠ 0) :
    Function.Injective (fun x : Completed m ↦ (z : Completed m) * x) := by
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  have loc : Function.Injective (algebraMap R (Stalk m)) :=
    IsLocalization.injective (Stalk m) m.1.primeCompl_le_nonZeroDivisors
  have hn : (z : Stalk m) ≠ 0 := by
    intro h
    apply hz
    apply loc
    simpa only [map_intCast, map_zero] using h
  have reg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Completed m)
    (mem_nonZeroDivisors_of_ne_zero hn)
  intro x y h
  apply reg
  simpa only [Algebra.smul_def, map_intCast] using h

/-- In every characteristic, an integer that is nonzero in the first domain is a
non-zero-divisor in the second ring. No reducedness hypothesis on the latter is used. -/
theorem int_mul_injective_of_equiv [IsDomain R] (e : profCompl R ≃+* profCompl S)
    (z : ℤ) (hz : (z : R) ≠ 0) : Function.Injective (fun x : S ↦ (z : S) * x) := by
  let f := (finiteTypeProfiniteEquiv R).toRingHom.comp
    (e.symm.toRingHom.comp (faithfulCompletionMap S))
  have hf : Function.Injective f :=
    (finiteTypeProfiniteEquiv R).injective.comp
      (e.symm.injective.comp (faithfulCompletionMap_injective S))
  intro x y h
  apply hf
  funext m
  apply completed_int_mul_injective m z hz
  let q := (Pi.evalRingHom (fun m : MaximalSpectrum R ↦ Completed m) m).comp f
  change (z : Completed m) * q x = (z : Completed m) * q y
  simpa only [map_mul, map_intCast] using congrArg q h

/-- In mixed characteristic, every nonzero rational integer acts injectively in the target. -/
theorem charZero_int_mul_injective [IsDomain R] [CharZero R]
    (e : profCompl R ≃+* profCompl S) (z : ℤ) (hz : z ≠ 0) :
    Function.Injective (fun x : S ↦ (z : S) * x) :=
  int_mul_injective_of_equiv e z (Int.cast_ne_zero.mpr hz)

end ProfiniteDomain.Reducedness


namespace ProfiniteDomain.Reducedness

open OMA.S_mo_361229 ProfiniteDomain.Decomposition

/-- If a finite extension is injective, the contractions of extended powers of any ideal
are cofinal below that ideal. This is Artin–Rees applied to the embedded base ring. -/
theorem finite_injection_contracts_power {A B : Type*} [CommRing A] [CommRing B]
    [IsNoetherianRing A] (f : A →+* B) (hfin : f.Finite) (hinj : Function.Injective f)
    (I : Ideal A) : ∃ n : ℕ, ((I ^ n).map f).comap f ≤ I := by
  letI := f.toAlgebra
  letI : Module.Finite A B := hfin
  let g : A →ₗ[A] B := Algebra.linearMap A B
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul I (LinearMap.range g)
  refine ⟨k + 1, ?_⟩
  intro x hx
  have hx' : g x ∈ I ^ (k + 1) • (⊤ : Submodule A B) ⊓ LinearMap.range g := by
    refine ⟨?_, ⟨x, rfl⟩⟩
    rw [Ideal.smul_top_eq_map]
    exact hx
  rw [hk (k + 1) (by omega), show k + 1 - k = 1 by omega, pow_one] at hx'
  have hle : I • (I ^ k • (⊤ : Submodule A B) ⊓ LinearMap.range g) ≤ I • LinearMap.range g :=
    smul_mono_right _ inf_le_right
  have hmem : g x ∈ I • LinearMap.range g := hle hx'
  have hm : Submodule.map g (I • (⊤ : Submodule A A)) = I • LinearMap.range g := by
    rw [Submodule.map_smul'', Submodule.map_top]
  rw [← hm, Ideal.smul_eq_mul, Ideal.mul_top] at hmem
  obtain ⟨a, ha, heq⟩ := hmem
  exact hinj heq ▸ ha

/-- Frobenius is finite for any finite-type integer algebra of positive prime
characteristic. Reducedness is unnecessary for finiteness. -/
theorem finite_frobenius (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]
    (p : ℕ) [Fact p.Prime] [CharP R p] : (frobenius R p).Finite := by
  let f := frobenius R p
  apply RingHom.IsIntegral.to_finite
  · intro x
    letI := f.toAlgebra
    change IsIntegral R x
    apply IsIntegral.of_pow (n := p) (Fact.out : p.Prime).pos
    exact f.isIntegralElem_map
  · apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ R)
    rw [show (frobenius R p).comp (algebraMap ℤ R) = algebraMap ℤ R by
      exact Subsingleton.elim _ _]
    exact RingHom.finiteType_algebraMap.mpr inferInstance

/-- A finite-index topology that separates one fixed power from zero has reduced
inverse limit. The finite quotients themselves may contain nilpotents. -/
theorem reduced_completion_of_power_detection (R : Type) [CommRing R] (p : ℕ) (hp : 1 < p)
    (detect : ∀ I : FinIdeal R, ∃ J : FinIdeal R, J.1 ≤ I.1 ∧
      ∀ x : R, x ^ p ∈ J.1 → x ∈ I.1) : IsReduced (profCompl R) := by
  apply Ideal.isRadical_bot_iff.mp
  apply (Ideal.isRadical_iff_pow_one_lt (I := (⊥ : Ideal (profCompl R))) p hp).mpr
  intro x hx
  change x ^ p = 0 at hx
  change x = 0
  apply Subtype.ext
  funext I
  obtain ⟨J, hJI, hj⟩ := detect I
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val J)
  have hpJ : (x.val J) ^ p = 0 := congrArg (fun y : profCompl R ↦ y.val J) hx
  have hav : a ^ p ∈ J.1 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_pow, ha, hpJ]
  change x.val I = 0
  rw [← x.property J I hJI, ← ha]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hj a hav)

/-- Frobenius regularity, Artin–Rees, and finite-index ideal powers give power
detection at all cofinite ideals of a finite-type reduced ring in characteristic p. -/
theorem finite_ideal_frobenius_detection (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]
    [IsReduced R] (p : ℕ) [Fact p.Prime] [CharP R p] (I : FinIdeal R) :
    ∃ J : FinIdeal R, J.1 ≤ I.1 ∧ ∀ x : R, x ^ p ∈ J.1 → x ∈ I.1 := by
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  letI : Finite (R ⧸ I.1) := I.2
  let f := frobenius R p
  have hi : Function.Injective f := by
    intro x y h
    apply sub_eq_zero.mp
    apply IsReduced.eq_zero
    refine ⟨p, ?_⟩
    change f (x - y) = 0
    rw [map_sub, h, sub_self]
  obtain ⟨k, hk⟩ := finite_injection_contracts_power f (finite_frobenius R p) hi I.1
  have hr : I.1 ≤ ((I.1 ^ k).map f).radical := by
    intro a ha
    refine ⟨k * p, ?_⟩
    rw [pow_mul]
    exact Ideal.mem_map_of_mem f (Ideal.pow_mem_pow ha k)
  obtain ⟨u, hu⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hr (IsNoetherian.noetherian _)
  let J : FinIdeal R := ⟨I.1 ^ (u + 1), Ideal.finite_quotient_pow (IsNoetherian.noetherian _) _⟩
  refine ⟨J, Ideal.pow_le_self (Nat.succ_ne_zero u), ?_⟩
  intro x hx
  apply hk
  exact hu ((Ideal.pow_le_pow_right (Nat.le_succ u) : I.1 ^ (u + 1) ≤ I.1 ^ u) hx)

theorem reduced_completion_of_charP (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]
    [IsReduced R] (p : ℕ) [Fact p.Prime] [CharP R p] : IsReduced (profCompl R) :=
  reduced_completion_of_power_detection R p (Fact.out : p.Prime).one_lt
    (finite_ideal_frobenius_detection R p)

/-- Reducedness descends under the exact registered completion isomorphism in
positive characteristic, even if the first ring has several minimal primes. -/
theorem reduced_of_completion_equiv_charP {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] [IsReduced R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (e : profCompl R ≃+* profCompl S) :
    IsReduced S := by
  letI : IsReduced (profCompl R) := reduced_completion_of_charP R p
  exact isReduced_of_injective (e.symm.toRingHom.comp (faithfulCompletionMap S))
    (e.symm.injective.comp (faithfulCompletionMap_injective S))

end ProfiniteDomain.Reducedness




namespace ProfiniteDomain.RealPointMass

open OMA.S_mo_361229 ProfiniteDomain.Decomposition Filter Topology

/-- The first-order terms of the Euler logarithm, evaluated on the real axis. -/
noncomputable def normalizedMass (A : Type) [CommRing A] (d : ℕ) (t : ℝ) : ℝ :=
  (∑' m : MaximalSpectrum A, (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + t))) /
    Real.log (1 / t)

variable {R S : Type} [CommRing R] [CommRing S]
  [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]

/-- Closed-point matching preserves the normalized point sum identically, even before
a convergence or asymptotic estimate is established. -/
theorem normalizedMass_eq (e : profCompl R ≃+* profCompl S) (d : ℕ) :
    normalizedMass R d = normalizedMass S d := by
  classical
  obtain ⟨σ, hσ⟩ := exists_closedPointMatching e
  funext t
  unfold normalizedMass
  congr 1
  calc
    _ = ∑' m : MaximalSpectrum R, (Nat.card (S ⧸ (σ m).1) : ℝ) ^ (-((d : ℝ) + t)) := by
      apply tsum_congr
      intro m
      obtain ⟨g⟩ := (hσ m).2
      rw [Nat.card_congr g.toEquiv]
    _ = _ := σ.tsum_eq (fun m : MaximalSpectrum S =>
      (Nat.card (S ⧸ m.1) : ℝ) ^ (-((d : ℝ) + t)))

/-- Number of ordinary minimal components of the specified dimension. -/
noncomputable def componentCount (A : Type) [CommRing A] (d : ℕ) : ℕ :=
  Nat.card {P : minimalPrimes A // ringKrullDim (A ⧸ P.1) = d}

/-- A single minimal prime in a reduced ring is zero and is prime. -/
theorem isDomain_iff_reduced_one_component (A : Type) [CommRing A] :
    IsDomain A ↔ IsReduced A ∧ Nat.card (minimalPrimes A) = 1 := by
  classical
  constructor
  · intro hd
    let : IsDomain A := hd
    refine ⟨inferInstance, ?_⟩
    rw [IsDomain.minimalPrimes_eq_singleton_bot A]
    exact Nat.card_unique
  · rintro ⟨hr, h1⟩
    obtain ⟨P, hP⟩ := Nat.card_eq_one_iff_exists.mp h1
    have hs : minimalPrimes A = {P.1} := by
      ext I
      exact ⟨fun h => congrArg Subtype.val (hP ⟨I,h⟩),
        fun h => (Set.mem_singleton_iff.mp h) ▸ P.2⟩
    have hi : sInf (minimalPrimes A) = nilradical A :=
      Ideal.sInf_minimalPrimes (I := (⊥ : Ideal A))
    rw [hs, sInf_singleton, nilradical_eq_bot_iff.mpr hr] at hi
    have hp : (⊥ : Ideal A).IsPrime := hi ▸ P.2.1.1
    exact (RingEquiv.quotientBot A).isDomain_iff.mp ((Ideal.Quotient.isDomain_iff_prime _).mpr hp)

/-- With every component in dimension d, counting just those components counts all of them. -/
theorem componentCount_of_equidimensional (A : Type) [CommRing A] (d : ℕ)
    (h : ∀ P : minimalPrimes A, ringKrullDim (A ⧸ P.1) = d) :
    componentCount A d = Nat.card (minimalPrimes A) := by
  apply Nat.card_congr
  exact { toFun := Subtype.val, invFun := fun P => ⟨P, h P⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }

/-- Once Serre's real-axis component estimates have been established on both sides,
an abstract completion isomorphism suffices to compare the component counts. -/
theorem componentCount_eq_of_limits (e : profCompl R ≃+* profCompl S) (d : ℕ)
    (r : Tendsto (normalizedMass R d) (𝓝[>] (0 : ℝ)) (𝓝 (componentCount R d : ℝ)))
    (s : Tendsto (normalizedMass S d) (𝓝[>] (0 : ℝ)) (𝓝 (componentCount S d : ℝ))) :
    componentCount R d = componentCount S d := by
  rw [normalizedMass_eq e d] at r
  exact_mod_cast tendsto_nhds_unique r s

/-- The registered conclusion from precisely the reducedness, dimension and real-axis
estimates. This theorem does not discharge or assume as axioms these hypotheses. -/
theorem domain_transfer_of_mass_estimates (e : profCompl R ≃+* profCompl S)
    (sourceDomain : IsDomain R) (targetReduced : IsReduced S) (d : ℕ)
    (rd : ∀ P : minimalPrimes R, ringKrullDim (R ⧸ P.1) = d)
    (sd : ∀ P : minimalPrimes S, ringKrullDim (S ⧸ P.1) = d)
    (r : Tendsto (normalizedMass R d) (𝓝[>] (0 : ℝ)) (𝓝 (componentCount R d : ℝ)))
    (s : Tendsto (normalizedMass S d) (𝓝[>] (0 : ℝ)) (𝓝 (componentCount S d : ℝ))) :
    IsDomain S := by
  have h := componentCount_eq_of_limits e d r s
  rw [componentCount_of_equidimensional R d rd, componentCount_of_equidimensional S d sd] at h
  exact (isDomain_iff_reduced_one_component S).2
    ⟨targetReduced, h.symm.trans ((isDomain_iff_reduced_one_component R).1 sourceDomain).2⟩

end ProfiniteDomain.RealPointMass




namespace ProfiniteDomain.PrimeEndgame

open OMA.S_mo_361229 ProfiniteDomain.Decomposition ProfiniteDomain.RealPointMass Filter Topology

variable {R S : Type} [CommRing R] [CommRing S] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]

/-- In prime characteristic, all minimal components of the target have the source's
dimension. This comparison uses the actual local rings and the unconditional field theorem. -/
theorem components_same_dimension [IsDomain R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (e : profCompl R ≃+* profCompl S) (P : minimalPrimes S) :
    ringKrullDim (S ⧸ P.1) = ringKrullDim R := by
  letI : Algebra (ZMod p) R := ZMod.algebra R p
  have hft : (algebraMap (ZMod p) R).FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ (ZMod p))
    rw [show (algebraMap (ZMod p) R).comp (algebraMap ℤ (ZMod p)) = algebraMap ℤ R from
      Subsingleton.elim _ _]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  let : Algebra.FiniteType (ZMod p) R := RingHom.finiteType_algebraMap.mp hft
  apply componentDimension_eq_of_sourceClosedDimensions e _ P
  intro m
  exact Components.localDimension_eq_global_of_finiteType_field (ZMod p) R m.1

/-- For a source domain in prime characteristic the geometric and reducedness inputs
are discharged: a leading-term estimate at the common dimension on each side suffices. -/
theorem domain_of_prime_characteristic_mass [IsDomain R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (e : profCompl R ≃+* profCompl S) (d : ℕ) (hd : ringKrullDim R = d)
    (r : Tendsto (normalizedMass R d) (𝓝[>] (0 : ℝ)) (𝓝 (componentCount R d : ℝ)))
    (s : Tendsto (normalizedMass S d) (𝓝[>] (0 : ℝ)) (𝓝 (componentCount S d : ℝ))) :
    IsDomain S := by
  apply domain_transfer_of_mass_estimates e inferInstance (Reducedness.reduced_of_completion_equiv_charP p e) d _ _ r s
  · intro P
    have hb : P.1 = ⊥ := Set.mem_singleton_iff.mp
      ((IsDomain.minimalPrimes_eq_singleton_bot R).le P.property)
    rw [hb]
    exact (ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R)).trans hd
  · intro P
    exact (components_same_dimension p e P).trans hd

end ProfiniteDomain.PrimeEndgame




namespace ProfiniteDomain.ArithmeticInvariants

open OMA.S_mo_361229 ProfiniteDomain.Decomposition

/-- A homomorphism from a ring to a finite field has a unique closed kernel, and
a homomorphism from that residue field to the target. -/
noncomputable def finiteFieldPointsFromResidues (A K : Type*) [CommRing A] [Field K] [Finite K] :
    ((m : MaximalSpectrum A) × ((A ⧸ m.1) →+* K)) ≃ (A →+* K) := by
  classical
  let assemble : ((m : MaximalSpectrum A) × ((A ⧸ m.1) →+* K)) → (A →+* K) :=
    fun x => x.2.comp (Ideal.Quotient.mk x.1.1)
  have kernel (m : MaximalSpectrum A) (u : (A ⧸ m.1) →+* K) :
      RingHom.ker (assemble ⟨m, u⟩) = m.1 := by
    let := Ideal.Quotient.field m.1
    exact (RingHom.ker_comp_of_injective _ u.injective).trans Ideal.mk_ker
  apply Equiv.ofBijective assemble
  constructor
  · rintro ⟨m, u⟩ ⟨n, v⟩ h
    have hmn : m = n := MaximalSpectrum.ext
      ((kernel m u).symm.trans ((congrArg RingHom.ker h).trans (kernel n v)))
    subst n
    have huv : u = v := by
      apply RingHom.ext
      intro z
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact DFunLike.congr_fun h x
    cases huv
    rfl
  · intro f
    let : Finite (A ⧸ (RingHom.ker f)) := Finite.of_injective f.kerLift f.kerLift_injective
    let : IsDomain (A ⧸ (RingHom.ker f)) := (Ideal.Quotient.isDomain_iff_prime (RingHom.ker f)).mpr (RingHom.ker_isPrime f)
    let m : MaximalSpectrum A :=
      ⟨(RingHom.ker f), Ideal.Quotient.maximal_of_isField (RingHom.ker f) (Finite.isField_of_domain _)⟩
    refine ⟨⟨m, f.kerLift⟩, ?_⟩
    exact RingHom.ext fun x => f.kerLift_mk x

private def precomposeFieldPoint {A B K : Type*} [CommRing A] [CommRing B] [CommRing K]
    (g : A ≃+* B) : (A →+* K) ≃ (B →+* K) where
  toFun f := f.comp g.symm.toRingHom
  invFun f := f.comp g.toRingHom
  left_inv f := RingHom.ext fun x => by simp
  right_inv f := RingHom.ext fun x => by simp

/-- The registered profinite completion determines the set of points with values
in any given finite field up to bijection. -/
theorem finiteFieldPoints_equiv {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
    (e : profCompl R ≃+* profCompl S) (K : Type*) [Field K] [Finite K] :
    Nonempty ((R →+* K) ≃ (S →+* K)) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_closedPointMatching e
  let h (m : MaximalSpectrum R) :
      ((R ⧸ m.1) →+* K) ≃ ((S ⧸ (σ m).1) →+* K) :=
    precomposeFieldPoint (Classical.choice (hσ m).2)
  exact ⟨((finiteFieldPointsFromResidues R K).symm.trans (σ.sigmaCongr h)).trans
    (finiteFieldPointsFromResidues S K)⟩

/-- Equality of all finite-field point counts, including every extension degree at
every prime. Both homomorphism sets are finite for these finite-type algebras. -/
theorem finiteFieldPoints_card_eq {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
    (e : profCompl R ≃+* profCompl S) (K : Type*) [Field K] [Finite K] :
    Nat.card (R →+* K) = Nat.card (S →+* K) := by
  obtain ⟨g⟩ := finiteFieldPoints_equiv e K
  exact Nat.card_congr g

end ProfiniteDomain.ArithmeticInvariants

namespace ProfiniteDomain.FrobeniusCounts

/-- The number of fixed points on one orbit of length r under the nth power. -/
def orbitContribution (r n : ℕ) : ℕ := if r ∣ n then r else 0

/-- At arbitrarily large degrees, two nonempty Frobenius orbits have at least
one more fixed point than a single orbit of any given size. Hence a lower
point bound from two disjoint components already contradicts a one-orbit
source, without estimating the intersections of all target components. -/
theorem two_orbits_exceed_one (r s t N : ℕ) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    ∃ n : ℕ, N ≤ n ∧ orbitContribution r n < orbitContribution s n + orbitContribution t n := by
  by_cases h : r ∣ s
  · let n := (N + 1) * (r * s * t)
    have hprod : 0 < r * s * t := Nat.mul_pos (Nat.mul_pos hr hs) ht
    have hn : N + 1 ≤ n := Nat.le_mul_of_pos_right _ hprod
    have hd : r * s * t ∣ n := dvd_mul_left _ _
    have dr : r ∣ n := (dvd_mul_right r s).trans ((dvd_mul_right (r * s) t).trans hd)
    have ds : s ∣ n := (dvd_mul_left s r).trans ((dvd_mul_right (r * s) t).trans hd)
    have dt : t ∣ n := (dvd_mul_left t (r * s)).trans hd
    refine ⟨n, by omega, ?_⟩
    simp only [orbitContribution, if_pos dr, if_pos ds, if_pos dt]
    have := Nat.le_of_dvd hs h
    omega
  · let k := (N + 1) * (r * s)
    have hk : N + 1 ≤ k := Nat.le_mul_of_pos_right _ (Nat.mul_pos hr hs)
    have hd : r * s ∣ k := dvd_mul_left _ _
    have dr : r ∣ k := (dvd_mul_right r s).trans hd
    have ds : s ∣ k := (dvd_mul_left s r).trans hd
    have dr' : ¬ r ∣ s + k := fun hx => h ((Nat.dvd_add_iff_left dr).mpr hx)
    have ds' : s ∣ s + k := dvd_add (dvd_refl _) ds
    refine ⟨s + k, by omega, ?_⟩
    simp only [orbitContribution, if_neg dr', if_pos ds']
    omega

/-- Uniform errors of less than one third for two disjoint source pieces and
the ambient count are incompatible with a single-orbit leading coefficient. -/
theorem no_two_orbit_point_bounds
    (r s t : ℕ) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (X Y Z : ℕ → ℝ) (N : ℕ)
    (separate : ∀ n, N ≤ n → Y n + Z n ≤ X n)
    (hx : ∀ n, N ≤ n → |X n - orbitContribution r n| < 1 / 3)
    (hy : ∀ n, N ≤ n → |Y n - orbitContribution s n| < 1 / 3)
    (hz : ∀ n, N ≤ n → |Z n - orbitContribution t n| < 1 / 3) : False := by
  obtain ⟨n, hn, hgap⟩ := two_orbits_exceed_one r s t N hr hs ht
  have gap : (orbitContribution r n : ℝ) + 1 ≤
      (orbitContribution s n : ℝ) + orbitContribution t n := by exact_mod_cast hgap
  have hu := (abs_lt.mp (hx n hn)).2
  have hv := (abs_lt.mp (hy n hn)).1
  have hw := (abs_lt.mp (hz n hn)).1
  linarith [separate n hn]

end ProfiniteDomain.FrobeniusCounts

namespace ProfiniteDomain.PointBounds

/-- All points on the first component, together with the points on the second
where b is nonzero, inject into the ambient point set. The argument works for
any two ideals; b is chosen inside the first and outside the second when both
pieces must be nonempty. -/
theorem two_component_open_point_count_le
    {k A F : Type*} [CommRing k] [CommRing A] [Field F] [Algebra k A] [Algebra k F]
    [Algebra.FiniteType k A] [Finite F] (P Q : Ideal A) (b : A) (hb : b ∈ P) :
    Nat.card ((A ⧸ P) →ₐ[k] F) +
      Nat.card (Localization.Away (Ideal.Quotient.mk Q b) →ₐ[k] F) ≤ Nat.card (A →ₐ[k] F) := by
  classical
  let X := (A ⧸ P) →ₐ[k] F
  let Y := Localization.Away (Ideal.Quotient.mk Q b) →ₐ[k] F
  let U := principalOpenPoints (k := k) (K := F) (Ideal.Quotient.mk Q b)
  let i : X → (A →ₐ[k] F) := fun f => f.comp (Ideal.Quotient.mkₐ k P)
  let j : Y → (A →ₐ[k] F) := fun f => (U f).1.comp (Ideal.Quotient.mkₐ k Q)
  have hi : Function.Injective i := by
    intro f g h
    exact Ideal.Quotient.algHom_ext k h
  have hj : Function.Injective j := by
    intro f g h
    apply U.injective
    exact Subtype.ext (Ideal.Quotient.algHom_ext k h)
  have sep (f : X) (g : Y) : i f ≠ j g := by
    intro heq
    have h := DFunLike.congr_fun heq b
    change f (Ideal.Quotient.mk P b) = (U g).1 (Ideal.Quotient.mk Q b) at h
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero] at h
    exact (U g).2 h.symm
  have hinj : Function.Injective (Sum.elim i j) := by
    rintro (f | g) (f' | g') heq
    · exact congrArg Sum.inl (hi heq)
    · exact (sep f g' heq).elim
    · exact (sep f' g heq.symm).elim
    · exact congrArg Sum.inr (hj heq)
  letI : Finite (A →ₐ[k] F) := finite_algHom_points
  letI : Finite X := Finite.of_injective i hi
  letI : Finite Y := Finite.of_injective j hj
  simpa only [Nat.card_sum] using Nat.card_le_card_of_injective (Sum.elim i j) hinj

end ProfiniteDomain.PointBounds




namespace ProfiniteDomain.FiniteExtensions

/-- Every positive degree occurs over the actual given finite coefficient field.
The algebra structure is constructed, rather than replacing the coefficient field
by an abstract field of the same cardinality. -/
theorem exists_extension (k : Type) [Field k] [Finite k] (n : ℕ) (hn : 0 < n) :
    ∃ (K : Type) (_field : Field K) (_algebra : Algebra k K),
      Finite K ∧ Module.finrank k K = n ∧ Nat.card K = Nat.card k ^ n := by
  classical
  letI := Fintype.ofFinite k
  obtain ⟨p, hchar, _r, hp, _hc⟩ := FiniteField.card' k
  letI : CharP k p := hchar
  letI : Fact p.Prime := ⟨hp⟩
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  let r := Module.finrank (ZMod p) k
  have hr : 0 < r := Module.finrank_pos
  let K := GaloisField p (r * n)
  have hK : Module.finrank (ZMod p) K = r * n :=
    GaloisField.finrank p (mul_ne_zero (Nat.ne_of_gt hr) (Nat.ne_of_gt hn))
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (F := ZMod p) (K := k) (L := K) (by rw [hK]; exact dvd_mul_right r n)
  letI : Algebra k K := f.toRingHom.toAlgebra
  letI : IsScalarTower (ZMod p) k K :=
    IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  have hdegree : Module.finrank k K = n := by
    have hmul := Module.finrank_mul_finrank (ZMod p) k K
    rw [hK] at hmul
    exact Nat.eq_of_mul_eq_mul_left hr hmul
  refine ⟨K, inferInstance, inferInstance, inferInstance, hdegree, ?_⟩
  rw [Module.natCard_eq_pow_finrank (K := k), hdegree]

end ProfiniteDomain.FiniteExtensions

namespace ProfiniteDomain.PrimeEndgame

open FrobeniusCounts

/-- A single positive orbit on every integral variety of a given dimension
rules out two distinct minimal components on an equidimensional reduced target
with the same finite-field point counts as an integral source. -/
theorem domain_of_equal_periodic_points
    (k R S : Type) [Field k] [Finite k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] [Algebra.FiniteType k R] [Algebra.FiniteType k S]
    [IsDomain R] [Nontrivial S] [IsReduced S] (d : ℕ) (hd : ringKrullDim R = d)
    (dims : ∀ P : minimalPrimes S, ringKrullDim (S ⧸ P.1) = d)
    (same : ∀ (F : Type) [Field F] [Algebra k F] [Finite F],
      Nat.card (R →ₐ[k] F) = Nat.card (S →ₐ[k] F))
    (period : ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A],
      ringKrullDim A = d → ∃ r : ℕ, 0 < r ∧ ∃ M : ℕ,
        ∀ (F : Type) [Field F] [Algebra k F] [Finite F], M ≤ Nat.card F →
        |(Nat.card (A →ₐ[k] F) : ℝ) / (Nat.card F : ℝ)^d -
          (orbitContribution r (Module.finrank k F) : ℝ)| ≤ 1/4) : IsDomain S := by
  classical
  apply (RealPointMass.isDomain_iff_reduced_one_component S).2
  obtain ⟨P⟩ : Nonempty (minimalPrimes S) := Ideal.nonempty_minimalPrimes bot_ne_top
  refine ⟨inferInstance, Nat.card_eq_one_iff_exists.mpr ⟨P, ?_⟩⟩
  intro Q
  by_contra hne
  have hPQ : ¬ P.1 ≤ Q.1 := by
    intro hpq
    apply hne
    exact Subtype.ext (le_antisymm (Q.property.2 ⟨P.property.1.1, bot_le⟩ hpq) hpq)
  obtain ⟨b, hbP, hbQ⟩ : ∃ b : S, b ∈ P.1 ∧ b ∉ Q.1 := by
    by_contra! h
    exact hPQ h
  letI : P.1.IsPrime := P.property.1.1
  letI : Q.1.IsPrime := Q.property.1.1
  let c := Ideal.Quotient.mk Q.1 b
  have hc : c ≠ 0 := fun h => hbQ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  let T := Localization.Away c
  letI : IsDomain T := IsLocalization.Away.isDomain T hc
  letI : Algebra.FiniteType k T := Algebra.FiniteType.trans
    (R := k) (S := S ⧸ Q.1) (A := T) inferInstance inferInstance
  obtain ⟨r, hr, U, hU⟩ := period R hd
  obtain ⟨s, hs, V, hV⟩ := period (S ⧸ P.1) (dims P)
  obtain ⟨t, ht, W, hW⟩ := period T
    ((PointBounds.ringKrullDim_away_eq_of_affine_domain k (S ⧸ Q.1) c hc).trans (dims Q))
  let N := max 1 (max U (max V W))
  obtain ⟨n, hn, gap⟩ := two_orbits_exceed_one r s t N hr hs ht
  have hpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hn)
  obtain ⟨F, iF, aF, finF, hdeg, hsize⟩ := FiniteExtensions.exists_extension k n hpos
  letI : Field F := iF
  letI : Algebra k F := aF
  letI : Finite F := finF
  have hlarge : N ≤ Nat.card F := by
    rw [hsize]
    letI := Fintype.ofFinite k
    have hcard : 1 < Nat.card k := by simpa only [Nat.card_eq_fintype_card] using (Fintype.one_lt_card (α := k))
    exact hn.trans (Nat.lt_pow_self hcard).le
  have hu := hU F (((le_max_left U _).trans (le_max_right 1 _)).trans hlarge)
  have hv := hV F ((((le_max_left V W).trans (le_max_right U _)).trans (le_max_right 1 _)).trans hlarge)
  have hw := hW F ((((le_max_right V W).trans (le_max_right U _)).trans (le_max_right 1 _)).trans hlarge)
  rw [hdeg, same F] at hu
  rw [hdeg] at hv hw
  have hsplit := PointBounds.two_component_open_point_count_le (k := k) (F := F) P.1 Q.1 b hbP
  have hsplit' : (Nat.card ((S ⧸ P.1) →ₐ[k] F) : ℝ) + Nat.card (T →ₐ[k] F) ≤
      Nat.card (S →ₐ[k] F) := by exact_mod_cast hsplit
  have sep := div_le_div_of_nonneg_right hsplit' (show 0 ≤ (Nat.card F : ℝ)^d by positivity)
  rw [add_div] at sep
  have gap' : (orbitContribution r n : ℝ) + 1 ≤
      (orbitContribution s n : ℝ) + orbitContribution t n := by exact_mod_cast gap
  linarith [(abs_le.mp hu).2, (abs_le.mp hv).1, (abs_le.mp hw).1]

end ProfiniteDomain.PrimeEndgame

namespace ProfiniteDomain.PrimeEndgame

open OMA.S_mo_361229

/-- Morphisms of rings in characteristic p automatically respect the prime subfield. -/
def primeFieldPointsEquiv (p : ℕ) (A F : Type*) [CommRing A] [CommRing F]
    [Algebra (ZMod p) A] [Algebra (ZMod p) F] :
    (A →+* F) ≃ (A →ₐ[ZMod p] F) where
  toFun f := { f with commutes' := fun x =>
    DFunLike.congr_fun (Subsingleton.elim (f.comp (algebraMap (ZMod p) A))
      (algebraMap (ZMod p) F)) x }
  invFun g := g.toRingHom
  left_inv _ := rfl
  right_inv _ := rfl

private theorem finiteType_prime_subfield (p : ℕ) (A : Type*) [CommRing A]
    [Algebra.FiniteType ℤ A] [Algebra (ZMod p) A] : Algebra.FiniteType (ZMod p) A := by
  apply RingHom.finiteType_algebraMap.mp
  apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ (ZMod p))
  rw [show (algebraMap (ZMod p) A).comp (algebraMap ℤ (ZMod p)) = algebraMap ℤ A from
    Subsingleton.elim _ _]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

/-- The registered transfer in characteristic p follows from the single-orbit
estimate on integral affine algebras over the prime subfield. -/
theorem domain_of_prime_periodic_estimate
    (p : ℕ) [Fact p.Prime] (R S : Type) [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] [IsDomain R] [CharP R p]
    (e : profCompl R ≃+* profCompl S)
    (period : ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra (ZMod p) A]
      [Algebra.FiniteType (ZMod p) A] (d : ℕ), ringKrullDim A = d →
        ∃ r : ℕ, 0 < r ∧ ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra (ZMod p) F] [Finite F],
          M ≤ Nat.card F → |(Nat.card (A →ₐ[ZMod p] F) : ℝ) / (Nat.card F : ℝ)^d -
            (FrobeniusCounts.orbitContribution r (Module.finrank (ZMod p) F) : ℝ)| ≤ 1/4) :
    IsDomain S := by
  classical
  have h01 := Reducedness.intCast_eq_iff e 0 1
  simp only [Int.cast_zero, Int.cast_one] at h01
  letI : Nontrivial S := ⟨⟨0, 1, fun h => (zero_ne_one : (0 : R) ≠ 1) (h01.mpr h)⟩⟩
  have hzero := Reducedness.intCast_eq_iff e (p : ℤ) 0
  simp only [Int.cast_natCast, Int.cast_zero] at hzero
  letI : CharP S p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    (hzero.mp (CharP.cast_eq_zero R p))
  letI : Algebra (ZMod p) R := ZMod.algebra R p
  letI : Algebra (ZMod p) S := ZMod.algebra S p
  letI : Algebra.FiniteType (ZMod p) R := finiteType_prime_subfield p R
  letI : Algebra.FiniteType (ZMod p) S := finiteType_prime_subfield p S
  letI : IsReduced S := Reducedness.reduced_of_completion_equiv_charP p e
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (α := R)
  letI : m.IsMaximal := hm
  obtain ⟨d, height⟩ := Components.exists_uniform_maxHeight_of_finiteType_field (ZMod p) R
  have hd : ringKrullDim R = (d : WithBot ℕ∞) := by
    rw [← Components.localDimension_eq_global_of_finiteType_field (ZMod p) R m,
      IsLocalization.AtPrime.ringKrullDim_eq_height m, height m hm] <;> rfl
  apply domain_of_equal_periodic_points (ZMod p) R S d hd (fun P => (components_same_dimension p e P).trans hd)
  · intro F _ _ _
    exact (Nat.card_congr (primeFieldPointsEquiv p R F)).symm.trans
      ((ArithmeticInvariants.finiteFieldPoints_card_eq e F).trans (Nat.card_congr (primeFieldPointsEquiv p S F)))
  · intro A _ _ _ _ hA
    exact period A d hA

end ProfiniteDomain.PrimeEndgame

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
