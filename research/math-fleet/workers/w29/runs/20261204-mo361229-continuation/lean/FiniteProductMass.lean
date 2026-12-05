module

public import NumberFieldOpenMass
public import NormalizedOpenDimension

@[expose] public section

namespace ProfiniteDomain.FiniteProductMass

open Filter Topology

noncomputable def weight (A : Type) [CommRing A] (t : ℝ) (m : MaximalSpectrum A) : ℝ :=
  (Nat.card (A ⧸ m.asIdeal) : ℝ) ^ (-(t + 1))

noncomputable def mass (A : Type) [CommRing A] (t : ℝ) : ℝ :=
  (∑' m : MaximalSpectrum A, weight A t m) / Real.log (1 / t)

noncomputable def closedEquiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    MaximalSpectrum A ≃ MaximalSpectrum B where
  toFun m := ⟨m.asIdeal.map e, inferInstance⟩
  invFun n := ⟨n.asIdeal.map e.symm, inferInstance⟩
  left_inv m := MaximalSpectrum.ext (by
    simp only [Ideal.map_symm]
    exact Ideal.comap_map_of_bijective e e.bijective)
  right_inv n := MaximalSpectrum.ext (by
    simp only [Ideal.map_symm]
    exact Ideal.map_comap_of_surjective e e.surjective _)

theorem mass_eq_of_equiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    mass A = mass B := by
  funext t
  unfold mass
  congr 1
  calc
    _ = ∑' m : MaximalSpectrum A, weight B t (closedEquiv e m) := by
      apply tsum_congr
      intro m
      unfold weight
      rw [Nat.card_congr (Ideal.quotientEquiv m.asIdeal (closedEquiv e m).asIdeal e rfl).toEquiv]
    _ = _ := (closedEquiv e).tsum_eq (weight B t)

variable {ι : Type} [Fintype ι] (A : ι → Type) [∀ i, CommRing (A i)]

private noncomputable def toProduct : (Σ i, MaximalSpectrum (A i)) → MaximalSpectrum (∀ i, A i)
  | ⟨i, m⟩ => ⟨m.asIdeal.comap (Pi.evalRingHom A i),
      Ideal.comap_isMaximal_of_surjective _ (Function.surjective_eval i)⟩

noncomputable def productClosedEquiv : (Σ i, MaximalSpectrum (A i)) ≃ MaximalSpectrum (∀ i, A i) :=
  Equiv.ofBijective (toProduct A) <| by
    constructor
    · rintro ⟨i, p⟩ ⟨j, q⟩ h
      have hspec : PrimeSpectrum.sigmaToPi A ⟨i, ⟨p.asIdeal, p.isMaximal.isPrime⟩⟩ =
          PrimeSpectrum.sigmaToPi A ⟨j, ⟨q.asIdeal, q.isMaximal.isPrime⟩⟩ :=
        PrimeSpectrum.ext (congrArg MaximalSpectrum.asIdeal h)
      have he := PrimeSpectrum.sigmaToPi_injective A hspec
      have hij := congrArg Sigma.fst he
      change i = j at hij
      subst j
      have heq : (⟨p.asIdeal, p.isMaximal.isPrime⟩ : PrimeSpectrum (A i)) =
          ⟨q.asIdeal, q.isMaximal.isPrime⟩ := eq_of_heq (Sigma.mk.inj he).2
      obtain rfl : p = q := MaximalSpectrum.ext (congrArg PrimeSpectrum.asIdeal heq)
      rfl
    · intro M
      obtain ⟨i, q, h⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq
        (⟨M.asIdeal, M.isMaximal.isPrime⟩ : PrimeSpectrum (∀ i, A i))
      let π := Pi.evalRingHom A i
      have hs : Function.Surjective π := Function.surjective_eval i
      have hc : q.asIdeal.comap π = M.asIdeal := congrArg PrimeSpectrum.asIdeal h
      letI : (q.asIdeal.comap π).IsMaximal := hc.symm ▸ M.isMaximal
      have hqm : q.asIdeal.IsMaximal := by
        have hmap : ((q.asIdeal.comap π).map π).IsMaximal :=
          Ideal.IsMaximal.map_of_surjective_of_ker_le hs (Ideal.ker_le_comap π)
        rwa [Ideal.map_comap_of_surjective π hs] at hmap
      exact ⟨⟨i, ⟨q.asIdeal, hqm⟩⟩, MaximalSpectrum.ext hc⟩

private theorem product_weight (i : ι) (m : MaximalSpectrum (A i)) (t : ℝ) :
    weight (∀ i, A i) t (productClosedEquiv A ⟨i, m⟩) = weight (A i) t m := by
  let f := Pi.evalRingHom A i
  let e : ((∀ i, A i) ⧸ m.asIdeal.comap f) ≃+* (A i ⧸ m.asIdeal) :=
    RingEquiv.ofBijective (Ideal.quotientMap m.asIdeal f le_rfl)
      ⟨Ideal.quotientMap_injective, Ideal.quotientMap_surjective (Function.surjective_eval i)⟩
  unfold weight
  change (Nat.card ((∀ i, A i) ⧸ m.asIdeal.comap f) : ℝ) ^ _ = _
  rw [Nat.card_congr e.toEquiv]

theorem mass_product (t : ℝ) (h : ∀ i, Summable (weight (A i) t)) :
    mass (∀ i, A i) t = ∑ i, mass (A i) t := by
  let f (s : Σ i, MaximalSpectrum (A i)) := weight (A s.1) t s.2
  have hf : Summable f := (summable_sigma_of_nonneg
    (show ∀ s, 0 ≤ f s from fun s => Real.rpow_nonneg (Nat.cast_nonneg _) _)).2
    ⟨h, Summable.of_finite⟩
  unfold mass
  rw [← Finset.sum_div]
  congr 1
  calc
    _ = ∑' s : Σ i, MaximalSpectrum (A i), weight (∀ i, A i) t (productClosedEquiv A s) :=
      ((productClosedEquiv A).tsum_eq _).symm
    _ = ∑' s, f s := tsum_congr fun ⟨i, m⟩ => product_weight A i m t
    _ = _ := by simpa only [tsum_fintype] using hf.tsum_sigma' h

theorem product_mass_order (c : ι → ℝ)
    (hSummable : ∀ t > 0, ∀ i, Summable (weight (A i) t))
    (hLimit : ∀ i, Tendsto (mass (A i)) (𝓝[>] (0 : ℝ)) (𝓝 (c i))) :
    Tendsto (mass (∀ i, A i)) (𝓝[>] (0 : ℝ)) (𝓝 (∑ i, c i)) := by
  have h := tendsto_finsetSum (s := Finset.univ) fun i _ => hLimit i
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (mass_product A t (hSummable t ht)).symm

open NumberField ProfiniteDomain.NumberFieldClosedPointMass

/-- Absolute convergence on a principal open of a number ring follows by
restriction of the convergent series over all of its maximal ideals. -/
theorem summable_number_ring_open (K : Type) [Field K] [NumberField K]
    (a : RingOfIntegers K) (t : ℝ) (ht : 0 < t) :
    Summable (weight (Localization.Away a) t) := by
  let e := Decomposition.closedPointsLocalizedEquiv (RingOfIntegers K) a
  let g := fun m : {m : MaximalSpectrum (RingOfIntegers K) // a ∉ m.asIdeal} =>
    residueWeight K t m.1
  have hg : Summable g := (residueWeight_summable K t ht).subtype _
  have hs : Summable (g ∘ e) := e.summable_iff.mpr hg
  apply hs.congr
  intro m
  change (Nat.card (RingOfIntegers K ⧸ (e m).1.asIdeal) : ℝ) ^ _ = _
  rw [Nat.card_congr (Decomposition.localizedResidueEquiv (RingOfIntegers K) a m).toEquiv]
  rfl

/-- In arithmetic dimension one the mass of a finite product of number-ring
opens determines its number of factors. -/
theorem number_ring_factors_eq_one (K : Type) [Field K] [NumberField K]
    (a : RingOfIntegers K) (ha : a ≠ 0)
    (F : ι → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (b : ∀ i, RingOfIntegers (F i)) (hb : ∀ i, b i ≠ 0)
    {R S : Type} [CommRing R] [CommRing S]
    (eR : R ≃+* Localization.Away a) (eS : S ≃+* (∀ i, Localization.Away (b i)))
    (hmatch : mass R = mass S) : Fintype.card ι = 1 := by
  let X := fun i => Localization.Away (b i)
  have hp : Tendsto (mass (∀ i, X i)) (𝓝[>] (0 : ℝ)) (𝓝 (Fintype.card ι : ℝ)) := by
    simpa using product_mass_order X (fun _ => (1 : ℝ))
      (fun t ht i => summable_number_ring_open (F i) (b i) t ht)
      (fun i => principal_open_mass_order_one (F i) (b i) (hb i))
  have h1 : Tendsto (mass (Localization.Away a)) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) :=
    principal_open_mass_order_one K a ha
  rw [← mass_eq_of_equiv eR, hmatch, mass_eq_of_equiv eS] at h1
  exact_mod_cast tendsto_nhds_unique hp h1

open OMA.S_mo_361229 ProfiniteDomain.Decomposition

/-- The profinite-completion matching preserves the mass on the actual rings
obtained by inverting the same rational integer, at every real parameter. -/
theorem mass_integer_open_eq {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] (e : profCompl R ≃+* profCompl S)
    (z : ℤ) : mass (Localization.Away (z : R)) = mass (Localization.Away (z : S)) := by
  obtain ⟨σ, hσ⟩ := exists_matching_away e z
  let a := closedPointsLocalizedEquiv R (z : R)
  let b := closedPointsLocalizedEquiv S (z : S)
  let τ := (a.trans σ).trans b.symm
  funext t
  unfold mass
  congr 1
  calc
    _ = ∑' r : MaximalSpectrum (Localization.Away (z : R)),
          weight (Localization.Away (z : S)) t (τ r) := by
      apply tsum_congr
      intro r
      obtain ⟨g⟩ := (hσ (a r)).2
      have hsrc := Nat.card_congr (localizedResidueEquiv R (z : R) r).toEquiv
      have htgt := Nat.card_congr (localizedResidueEquiv S (z : S) (τ r)).toEquiv
      have hm : Nat.card (R ⧸ (a r).1.1) = Nat.card (S ⧸ (b (τ r)).1.1) := by
        rw [show b (τ r) = σ (a r) from b.apply_symm_apply _]
        exact Nat.card_congr g.toEquiv
      unfold weight
      rw [hsrc.symm.trans (hm.trans htgt)]
    _ = _ := τ.tsum_eq (weight (Localization.Away (z : S)) t)

/-- Domain transfer for rings admitting finite number-ring models on a common
integer open. The normalized mass forces one target factor, and injectivity of
localization descends domainhood to the original target. -/
theorem domain_transfer_of_number_ring_models {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] [IsDomain R]
    (e : profCompl R ≃+* profCompl S) (z : ℤ) (hz : (z : R) ≠ 0)
    (K : Type) [Field K] [NumberField K] (a : RingOfIntegers K) (ha : a ≠ 0)
    (F : ι → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (b : ∀ i, RingOfIntegers (F i)) (hb : ∀ i, b i ≠ 0)
    (eR : Localization.Away (z : R) ≃+* Localization.Away a)
    (eS : Localization.Away (z : S) ≃+* (∀ i, Localization.Away (b i))) : IsDomain S := by
  have hcnt := number_ring_factors_eq_one K a ha F b hb eR eS (mass_integer_open_eq e z)
  obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.mp hcnt
  letI : Unique ι := ⟨⟨i⟩, hi⟩
  let : IsDomain (Localization.Away (b default)) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ (powers_le_nonZeroDivisors_of_noZeroDivisors (hb default))
  exact domain_of_target_integer_open e z hz
    ((eS.trans (RingEquiv.piUnique (fun j => Localization.Away (b j)))).isDomain_iff.mpr inferInstance)

end ProfiniteDomain.FiniteProductMass
