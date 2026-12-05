module

public import FiniteBoundaryCover
public import MixedCharacteristicDomainTransfer

@[expose] public section

namespace ProfiniteDomain.TwoComponentMass

open ProfiniteDomain.Decomposition ProfiniteDomain.RealPointMass
open ProfiniteDomain.ArithmeticCoefficientFibers Filter Topology

/-- Over the product integer, every remaining closed point belongs to at
least one of the prescribed integer opens on the components. Each chosen
lift has the same residue field as the original closed point. -/
theorem integer_open_cover_weight_le {ι : Type} [Fintype ι]
    (A : Type) [CommRing A] [Algebra.FiniteType ℤ A] (I : ι → Ideal A)
    (cover : ∀ m : MaximalSpectrum A, ∃ i, I i ≤ m.asIdeal)
    (z : ι → ℤ) (n : ℤ) (hn : ∀ i, z i ∣ n) (d : ℕ) (t : ℝ)
    (hs : ∀ i, Summable (pointWeight (Localization.Away (z i : A ⧸ I i)) d t)) :
    Summable (pointWeight (Localization.Away (n : A)) d t) ∧
      tsum (pointWeight (Localization.Away (n : A)) d t) ≤
        ∑ i, tsum (pointWeight (Localization.Away (z i : A ⧸ I i)) d t) := by
  classical
  let B := fun i => A ⧸ I i
  let C := fun i => Localization.Away (z i : B i)
  let V := Localization.Away (n : A)
  letI ft (i : ι) : Algebra.FiniteType ℤ (B i) :=
    quotient_int_finiteType A (I i) _
  letI (i : ι) : @Algebra.FiniteType ℤ (B i) _ _ (Ring.toIntAlgebra (B i)) :=
    canonical_int_finiteType (B i) _ (ft i)
  let v := closedPointsLocalizedEquiv A (n : A)
  let q := fun i => quotientClosedPointsEquiv A (I i)
  let u := fun i => closedPointsLocalizedEquiv (B i) (z i : B i)
  let X := Σ i, MaximalSpectrum (C i)
  let f := fun x : X => pointWeight (C x.1) d t x.2
  let g := fun x : X => (q x.1 ((u x.1) x.2).1).1
  have lift (m : MaximalSpectrum V) : ∃ x : X, g x = (v m).1 := by
    obtain ⟨i, him⟩ := cover (v m).1
    let m₀ := (v m).1
    let y := (q i).symm ⟨m₀, him⟩
    have hy : (q i y).1 = m₀ := congrArg Subtype.val ((q i).apply_symm_apply ⟨m₀, him⟩)
    have hyz : (z i : B i) ∉ y.asIdeal := by
      intro hz
      obtain ⟨k, hnk⟩ := hn i
      have hmem : (z i : A) ∈ (q i y).1.asIdeal := by
        change Ideal.Quotient.mk (I i) (z i : A) ∈ y.asIdeal
        simpa only [map_intCast] using hz
      rw [hy] at hmem
      apply (v m).2
      have hval : (n : A) = (z i : A) * (k : A) := by rw [hnk, Int.cast_mul]
      exact (congrArg (fun b : A => b ∈ m₀.asIdeal) hval).mpr (m₀.asIdeal.mul_mem_right (k : A) hmem)
    let x := (u i).symm ⟨y, hyz⟩
    have hx : ((u i) x).1 = y := congrArg Subtype.val ((u i).apply_symm_apply ⟨y, hyz⟩)
    exact ⟨⟨i, x⟩, (congrArg (fun r => (q i r).1) hx).trans hy⟩
  choose j hj using lift
  have hi : Function.Injective j := by
    intro x y h
    apply v.injective
    apply Subtype.ext
    exact (hj x).symm.trans ((congrArg g h).trans (hj y))
  have wg (x : X) : pointWeight A d t (g x) = f x := by
    let r := ((u x.1) x.2).1
    have er := (quotientPointResidue A (I x.1) r).trans
      (localizedResidueEquiv (B x.1) (z x.1 : B x.1) x.2)
    change (Nat.card (A ⧸ (g x).asIdeal) : ℝ) ^ _ = _
    rw [Nat.card_congr er.toEquiv]
    rfl
  have wv (m : MaximalSpectrum V) : pointWeight A d t (v m).1 = pointWeight V d t m := by
    unfold pointWeight
    rw [Nat.card_congr (localizedResidueEquiv A (n : A) m).toEquiv]
  have hw (m : MaximalSpectrum V) : (f ∘ j) m = pointWeight V d t m :=
    (wg (j m)).symm.trans ((congrArg (pointWeight A d t) (hj m)).trans (wv m))
  have hf : Summable f := (summable_sigma_of_nonneg
    (show ∀ x, 0 ≤ f x from fun x => Real.rpow_nonneg (Nat.cast_nonneg _) _)).2
    ⟨hs, Summable.of_finite⟩
  refine ⟨(hf.comp_injective hi).congr hw, ?_⟩
  calc
    _ = tsum (f ∘ j) := (tsum_congr hw).symm
    _ ≤ tsum f := tsum_comp_le_tsum_of_inj hf (fun x => Real.rpow_nonneg (Nat.cast_nonneg _) _) hi
    _ = _ := by simpa only [tsum_fintype] using hf.tsum_sigma' hs

/-- A finite set of independently chosen component opens with order zero
produces a single nonzero integer open of the whole boundary with order zero. -/
theorem exists_zero_mass_integer_open_of_component_opens (A : Type) [CommRing A]
    [Algebra.FiniteType ℤ A] (d : ℕ)
    (h : ∀ P : minimalPrimes A, ∃ z : ℤ, z ≠ 0 ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (pointWeight (Localization.Away (z : A ⧸ P.1)) d t)) ∧
      Tendsto (normalizedMass (Localization.Away (z : A ⧸ P.1)) d) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∃ n : ℤ, n ≠ 0 ∧ ∀ m : ℤ, n ∣ m →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (pointWeight (Localization.Away (m : A)) d t)) ∧
      Tendsto (normalizedMass (Localization.Away (m : A)) d) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  letI := (minimalPrimes.finite_of_isNoetherianRing A).fintype
  choose z hnz hs hz using h
  let n := ∏ P, z P
  have hn : n ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun P _ => hnz P)
  have hdvd (P : minimalPrimes A) : z P ∣ n := Finset.dvd_prod_of_mem z (Finset.mem_univ P)
  have cover (m : MaximalSpectrum A) : ∃ P : minimalPrimes A, P.1 ≤ m.asIdeal := by
    obtain ⟨P, hP, hPm⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A)) (J := m.asIdeal) bot_le
    exact ⟨⟨P, hP⟩, hPm⟩
  have hall := Filter.eventually_all.mpr hs
  refine ⟨n, hn, fun m hnm => ?_⟩
  have hb := fun t => integer_open_cover_weight_le A (fun P : minimalPrimes A => P.1) cover z m (fun P => (hdvd P).trans hnm) d t
  refine ⟨hall.mono (fun t ht => (hb t ht).1), ?_⟩
  have hupper : Tendsto (fun t : ℝ => ∑ P, normalizedMass (Localization.Away (z P : A ⧸ P.1)) d t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using tendsto_finsetSum (s := Finset.univ) (fun i _ => hz i)
  have hlog : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ Real.log (1 / t) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with t h0 h1
    exact Real.log_nonneg ((one_le_div (show 0 < t from h0)).mpr h1.le)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · filter_upwards [hlog] with t ht
    exact div_nonneg (tsum_nonneg fun m => Real.rpow_nonneg (Nat.cast_nonneg _) _) ht
  · filter_upwards [hlog, hall] with t ht hst
    unfold normalizedMass
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (hb t hst).2 ht

end ProfiniteDomain.TwoComponentMass
