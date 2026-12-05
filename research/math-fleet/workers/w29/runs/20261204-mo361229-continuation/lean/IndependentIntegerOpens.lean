module

public import MixedCharacteristicDomainTransfer
public import FiniteProductMass
public import NumberFieldTargetModels

@[expose] public section

namespace ProfiniteDomain.TwoComponentMass

open ProfiniteDomain.Decomposition ProfiniteDomain.RealPointMass
open ProfiniteDomain.ArithmeticCoefficientFibers ProfiniteDomain.FiniteProductMass
open OMA.S_mo_361229 Filter Topology

/-- Closed-point mass at every exponent is preserved by an abstract ring equivalence. -/
theorem normalizedMass_congr {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) (d : ℕ) :
    normalizedMass A d = normalizedMass B d := by
  funext t
  change tsum (pointWeight A d t) / _ = tsum (pointWeight B d t) / _
  congr 1
  calc
    _ = ∑' m : MaximalSpectrum A, pointWeight B d t (closedEquiv e m) := by
      apply tsum_congr
      intro m
      unfold pointWeight
      rw [Nat.card_congr (Ideal.quotientEquiv m.asIdeal (closedEquiv e m).asIdeal e rfl).toEquiv]
    _ = _ := (closedEquiv e).tsum_eq (pointWeight B d t)

private theorem summable_quotient (A : Type) [CommRing A] (Q : Ideal A) (d : ℕ) (t : ℝ)
    (hs : Summable (pointWeight A d t)) : Summable (pointWeight (A ⧸ Q) d t) := by
  let j := fun m : MaximalSpectrum (A ⧸ Q) => (quotientClosedPointsEquiv A Q m).1
  have hj : Function.Injective j := Subtype.val_injective.comp (quotientClosedPointsEquiv A Q).injective
  apply (hs.comp_injective hj).congr
  intro m
  change (Nat.card (A ⧸ (j m).asIdeal) : ℝ) ^ _ = _
  rw [Nat.card_congr (quotientPointResidue A Q m).toEquiv]
  rfl

/-- On the positive series the weight of any principal open is bounded by
the weight of the original ring, including opens in an already punctured
component. -/
theorem open_weight_le (A : Type) [CommRing A] [Algebra.FiniteType ℤ A]
    (a : A) (d : ℕ) (t : ℝ) (hs : Summable (pointWeight A d t)) :
    Summable (pointWeight (Localization.Away a) d t) ∧
      tsum (pointWeight (Localization.Away a) d t) ≤ tsum (pointWeight A d t) := by
  let u := closedPointsLocalizedEquiv A a
  let j := fun m : MaximalSpectrum (Localization.Away a) => (u m).1
  have hj : Function.Injective j := Subtype.val_injective.comp u.injective
  have hw (m : MaximalSpectrum (Localization.Away a)) :
      (pointWeight A d t ∘ j) m = pointWeight (Localization.Away a) d t m := by
    change (Nat.card (A ⧸ (j m).asIdeal) : ℝ) ^ _ = _
    rw [Nat.card_congr (localizedResidueEquiv A a m).toEquiv]
    rfl
  refine ⟨(hs.comp_injective hj).congr hw, ?_⟩
  exact (tsum_congr hw).symm.le.trans (tsum_comp_le_tsum_of_inj hs
    (fun m => Real.rpow_nonneg (Nat.cast_nonneg _) _) hj)

/-- The two disjoint components may independently discard additional closed
subsets before their order-one estimates are applied. -/
theorem domain_of_component_subopen_masses (A : Type) [CommRing A] [Nontrivial A]
    [Algebra.FiniteType ℤ A] [IsReduced A] (d : ℕ)
    (hA : Tendsto (normalizedMass A d) (𝓝[>] (0 : ℝ)) (𝓝 1))
    (hclosed : ∀ P : minimalPrimes A, ∃ b : A ⧸ P.1,
      Tendsto (normalizedMass (Localization.Away b) d) (𝓝[>] 0) (𝓝 1))
    (hopen : ∀ (Q : minimalPrimes A) (a : A), a ∉ Q.1 →
      ∃ c : Localization.Away (Ideal.Quotient.mk Q.1 a),
        Tendsto (normalizedMass (Localization.Away c) d) (𝓝[>] 0) (𝓝 1)) :
    IsDomain A := by
  classical
  obtain ⟨Q⟩ := Ideal.nonempty_minimalPrimes (show (⊥ : Ideal A) ≠ ⊤ from bot_ne_top)
  apply (isDomain_iff_reduced_one_component A).2
  refine ⟨inferInstance, Nat.card_eq_one_iff_exists.mpr ⟨Q, fun P => ?_⟩⟩
  by_contra hPQ
  have hn : ¬ P.1 ≤ Q.1 := fun hle => hPQ (Subtype.ext
    (le_antisymm hle (Q.property.2 ⟨P.property.1.1, bot_le⟩ hle)))
  obtain ⟨a, haP, haQ⟩ : ∃ a : A, a ∈ P.1 ∧ a ∉ Q.1 := by
    by_contra! h
    exact hn fun a ha => h a ha
  let B := A ⧸ P.1
  let E := A ⧸ Q.1
  let x := Ideal.Quotient.mk Q.1 a
  let C := Localization.Away x
  letI ftB : Algebra.FiniteType ℤ B := quotient_int_finiteType A P.1 _
  letI : @Algebra.FiniteType ℤ B _ _ (Ring.toIntAlgebra B) := canonical_int_finiteType B _ ftB
  letI ftE : Algebra.FiniteType ℤ E := quotient_int_finiteType A Q.1 _
  letI : @Algebra.FiniteType ℤ E _ _ (Ring.toIntAlgebra E) := canonical_int_finiteType E _ ftE
  letI ftC : Algebra.FiniteType ℤ C := Algebra.FiniteType.trans (S := E) inferInstance inferInstance
  letI : @Algebra.FiniteType ℤ C _ _ (Ring.toIntAlgebra C) := canonical_int_finiteType C _ ftC
  obtain ⟨b, hb⟩ := hclosed P
  obtain ⟨c, hc⟩ := hopen Q a haQ
  have hpos := (hb.add hc).eventually (eventually_gt_nhds (show (3 : ℝ) / 2 < 1 + 1 by norm_num))
  have hsmall := hA.eventually (eventually_lt_nhds (show (1 : ℝ) < 3 / 2 by norm_num))
  have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      normalizedMass (Localization.Away b) d t + normalizedMass (Localization.Away c) d t ≤
        normalizedMass A d t := by
    filter_upwards [eventually_summable_of_positive_mass A d zero_lt_one hA, self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with t hs h0 h1
    have hlog : 0 ≤ Real.log (1 / t) := Real.log_nonneg ((one_le_div (show 0 < t from h0)).mpr h1.le)
    have hB := summable_quotient A P.1 d t hs
    have hC := (open_weight_le E x d t (summable_quotient A Q.1 d t hs)).1
    change tsum (pointWeight _ d t) / _ + tsum (pointWeight _ d t) / _ ≤ tsum (pointWeight _ d t) / _
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hlog
    exact (add_le_add (open_weight_le B b d t hB).2 (open_weight_le C c d t hC).2).trans
      (two_component_sum_le A P.1 Q.1 a haP d t hs)
  obtain ⟨t, hlarge, ht, hcomparison⟩ := (hpos.and (hsmall.and hbound)).exists
  exact (not_lt_of_ge hcomparison) (ht.trans hlarge)

/-- Closed points of D(zw) have the same local dimensions as their
contractions to D(z). -/
theorem uniform_stalk_on_smaller_open (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]
    (z w : ℤ) (D : WithBot ℕ∞)
    (h : ∀ m : MaximalSpectrum (Localization.Away (z : R)), ringKrullDim (Stalk m) = D)
    (r : MaximalSpectrum (Localization.Away ((z * w : ℤ) : R))) : ringKrullDim (Stalk r) = D := by
  let u := closedPointsLocalizedEquiv R (z : R)
  let v := closedPointsLocalizedEquiv R ((z * w : ℤ) : R)
  have hz : (z : R) ∉ (v r).1.asIdeal := by
    intro hs
    apply (v r).2
    simpa only [Int.cast_mul] using (v r).1.asIdeal.mul_mem_right (w : R) hs
  let m := u.symm ⟨(v r).1, hz⟩
  have he : (u m).1 = (v r).1 := congrArg Subtype.val (u.apply_symm_apply ⟨(v r).1, hz⟩)
  calc
    _ = ringKrullDim (Stalk (v r).1) := localizedClosedDimension _ _ _
    _ = ringKrullDim (Stalk (u m).1) := congrArg (fun s : MaximalSpectrum R => ringKrullDim (Stalk s)) he.symm
    _ = ringKrullDim (Stalk m) := (localizedClosedDimension R (z : R) m).symm
    _ = D := h m

/-- The characteristic-zero part of the registered problem requires only
one mass-one integer open for each individual arithmetic domain. The source
and the two domain pieces of a reducible target may choose different integers. -/
theorem charZero_domain_transfer_of_domain_integer_open_mass
    (massOpen : ∀ (A : Type) [CommRing A] [IsDomain A] [CharZero A] [Algebra.FiniteType ℤ A]
      (d : ℕ), ringKrullDim A = (d + 1 : ℕ) → ∃ w : ℤ, w ≠ 0 ∧
        Tendsto (normalizedMass (Localization.Away (w : A)) (d + 1)) (𝓝[>] (0 : ℝ)) (𝓝 1))
    {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [CharZero R]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] (e : profCompl R ≃+* profCompl S) :
    IsDomain S := by
  obtain ⟨z, hz, d, _, hdim, hlocal, _, _⟩ := exists_arithmetic_open_data e
  let T := Localization.Away (z : R)
  have hzR : (z : R) ≠ 0 := Int.cast_ne_zero.mpr hz
  have hpow := powers_le_nonZeroDivisors_of_noZeroDivisors hzR
  letI : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors T hpow
  letI : CharZero T := (RingHom.charZero_iff (ϕ := algebraMap R T) (IsLocalization.injective T hpow)).mp inferInstance
  letI ftT : Algebra.FiniteType ℤ T := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  letI : @Algebra.FiniteType ℤ T _ _ (Ring.toIntAlgebra T) := canonical_int_finiteType T _ ftT
  obtain ⟨w, hw, hmass⟩ := massOpen T d hdim
  let n := z * w
  let V := Localization.Away (n : R)
  let A := Localization.Away (n : S)
  have hnR : (n : R) ≠ 0 := Int.cast_ne_zero.mpr (mul_ne_zero hz hw)
  letI : IsDomain V := IsLocalization.isDomain_of_le_nonZeroDivisors V
    (powers_le_nonZeroDivisors_of_noZeroDivisors hnR)
  letI ftA : Algebra.FiniteType ℤ A := Algebra.FiniteType.trans (S := S) inferInstance inferInstance
  letI : @Algebra.FiniteType ℤ A _ _ (Ring.toIntAlgebra A) := canonical_int_finiteType A _ ftA
  letI : IsReduced S := Reducedness.reduced_of_exact_completion_equiv e
  have hmV : Tendsto (normalizedMass V (d + 1)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    rw [normalizedMass_congr (Spreading.iteratedIntegerOpenEquiv R z w) (d + 1)]
    exact hmass
  have hA := hmV
  rw [normalizedMass_integer_open_eq e n (d + 1)] at hA
  have hu (r : MaximalSpectrum V) : ringKrullDim (Stalk r) = (d + 1 : ℕ) :=
    uniform_stalk_on_smaller_open R z w _ (fun m => (hlocal m).trans hdim) r
  obtain ⟨σ, hσ⟩ := exists_localized_matching_dimensions e n
  obtain ⟨M, hM, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal V) bot_ne_top
  let r : MaximalSpectrum V := ⟨M, hM⟩
  letI : Nontrivial A := (σ r).toPrimeSpectrum.nontrivial
  have hdV : ringKrullDim V = (d + 1 : ℕ) := by
    apply le_antisymm
    · apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
      intro I hI
      letI : I.IsPrime := hI.isPrime
      let x : MaximalSpectrum V := ⟨I, hI⟩
      exact ((IsLocalization.AtPrime.ringKrullDim_eq_height I (Stalk x)).symm.trans (hu x)).le
    · exact (hu r).symm.le.trans ((IsLocalization.AtPrime.ringKrullDim_eq_height r.asIdeal (Stalk r)).le.trans
        (Ideal.height_le_ringKrullDim_of_ne_top r.isMaximal.ne_top))
  have hcomp (P : minimalPrimes A) : ringKrullDim (A ⧸ P.1) = (d + 1 : ℕ) :=
    (localized_componentDimension_eq e n (fun x => (hu x).trans hdV.symm) P).trans hdV
  have uniform (s : MaximalSpectrum A) : ringKrullDim (Stalk s) = (d + 1 : ℕ) := by
    obtain ⟨x, rfl⟩ := σ.surjective s
    exact (hσ x).symm.trans (hu x)
  apply domain_of_target_integer_open e n hnR
  apply domain_of_component_subopen_masses A (d + 1) hA
  · intro P
    letI : P.1.IsPrime := P.property.1.1
    letI : CharZero (A ⧸ P.1) := target_integer_open_component_charZero e n P
    letI ftP : Algebra.FiniteType ℤ (A ⧸ P.1) := quotient_int_finiteType A P.1 _
    letI : @Algebra.FiniteType ℤ (A ⧸ P.1) _ _ (Ring.toIntAlgebra (A ⧸ P.1)) := canonical_int_finiteType (A ⧸ P.1) _ ftP
    obtain ⟨b, _, hb⟩ := massOpen (A ⧸ P.1) d (hcomp P)
    exact ⟨(b : A ⧸ P.1), hb⟩
  · intro Q a ha
    let B := A ⧸ Q.1
    let b := Ideal.Quotient.mk Q.1 a
    let C := Localization.Away b
    letI : Q.1.IsPrime := Q.property.1.1
    letI : CharZero B := target_integer_open_component_charZero e n Q
    letI ftB : Algebra.FiniteType ℤ B := quotient_int_finiteType A Q.1 _
    letI : @Algebra.FiniteType ℤ B _ _ (Ring.toIntAlgebra B) := canonical_int_finiteType B _ ftB
    have hb : b ≠ 0 := fun h => ha (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have hbp := powers_le_nonZeroDivisors_of_noZeroDivisors hb
    letI : IsDomain C := IsLocalization.isDomain_of_le_nonZeroDivisors C hbp
    letI : CharZero C := (RingHom.charZero_iff (ϕ := algebraMap B C) (IsLocalization.injective C hbp)).mp inferInstance
    letI ftC : Algebra.FiniteType ℤ C := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
    letI : @Algebra.FiniteType ℤ C _ _ (Ring.toIntAlgebra C) := canonical_int_finiteType C _ ftC
    obtain ⟨c, _, hc⟩ := massOpen C d (component_open_dimension A _ uniform Q (hcomp Q) a ha)
    exact ⟨(c : C), hc⟩

end ProfiniteDomain.TwoComponentMass
