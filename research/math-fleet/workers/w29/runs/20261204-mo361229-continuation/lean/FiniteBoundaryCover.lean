module

public import PrincipalBoundaryMass

@[expose] public section

namespace ProfiniteDomain.TwoComponentMass

open ProfiniteDomain.ArithmeticCoefficientFibers ProfiniteDomain.RealPointMass
open Filter Topology

/-- Overlaps between finitely many closed pieces can only increase the sum
of their nonnegative point weights. A section chooses one occurrence of
each ambient point, preserving the full finite residue field. -/
theorem finite_closed_cover_weight_le {ι : Type} [Fintype ι]
    (A : Type) [CommRing A] (I : ι → Ideal A)
    (cover : ∀ m : MaximalSpectrum A, ∃ i, I i ≤ m.asIdeal)
    (d : ℕ) (t : ℝ) (hs : ∀ i, Summable (pointWeight (A ⧸ I i) d t)) :
    Summable (pointWeight A d t) ∧
      tsum (pointWeight A d t) ≤ ∑ i, tsum (pointWeight (A ⧸ I i) d t) := by
  classical
  let X := Σ i, MaximalSpectrum (A ⧸ I i)
  let f := fun v : X => pointWeight (A ⧸ I v.1) d t v.2
  let g := fun v : X => (quotientClosedPointsEquiv A (I v.1) v.2).1
  have hg : Function.Surjective g := by
    intro m
    obtain ⟨i, him⟩ := cover m
    let q := quotientClosedPointsEquiv A (I i)
    exact ⟨⟨i, q.symm ⟨m, him⟩⟩, congrArg Subtype.val (q.apply_symm_apply ⟨m, him⟩)⟩
  let j := Function.surjInv hg
  have hj : Function.RightInverse j g := Function.rightInverse_surjInv hg
  have hweight (v : X) : pointWeight A d t (g v) = f v := by
    change (Nat.card (A ⧸ (g v).asIdeal) : ℝ) ^ _ = _
    rw [Nat.card_congr (quotientPointResidue A (I v.1) v.2).toEquiv]
    rfl
  have hw (m : MaximalSpectrum A) : (f ∘ j) m = pointWeight A d t m :=
    (hweight (j m)).symm.trans (congrArg (pointWeight A d t) (hj m))
  have hf : Summable f := (summable_sigma_of_nonneg
    (show ∀ v, 0 ≤ f v from fun v => Real.rpow_nonneg (Nat.cast_nonneg _) _)).2
    ⟨hs, Summable.of_finite⟩
  refine ⟨(hf.comp_injective hj.injective).congr hw, ?_⟩
  calc
    _ = tsum (f ∘ j) := (tsum_congr hw).symm
    _ ≤ tsum f := tsum_comp_le_tsum_of_inj hf (fun v => Real.rpow_nonneg (Nat.cast_nonneg _) _) hj.injective
    _ = _ := by simpa only [tsum_fintype] using hf.tsum_sigma' hs

/-- A finite closed cover by negligible pieces is negligible, even when
several pieces meet or the original ring is nonreduced. -/
theorem zero_mass_of_finite_closed_cover {ι : Type} [Fintype ι]
    (A : Type) [CommRing A] (I : ι → Ideal A)
    (cover : ∀ m : MaximalSpectrum A, ∃ i, I i ≤ m.asIdeal)
    (d : ℕ) (hs : ∀ i, ∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (pointWeight (A ⧸ I i) d t))
    (hz : ∀ i, Tendsto (normalizedMass (A ⧸ I i) d) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (pointWeight A d t)) ∧
      Tendsto (normalizedMass A d) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  have hall := Filter.eventually_all.mpr hs
  refine ⟨hall.mono (fun t ht => (finite_closed_cover_weight_le A I cover d t ht).1), ?_⟩
  have hupper : Tendsto (fun t : ℝ => ∑ i, normalizedMass (A ⧸ I i) d t)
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
    exact div_le_div_of_nonneg_right (finite_closed_cover_weight_le A I cover d t hst).2 ht

/-- It suffices to estimate the reduced irreducible components of a
Noetherian closed boundary. -/
theorem zero_mass_of_minimal_components (A : Type) [CommRing A] [IsNoetherianRing A] (d : ℕ)
    (hs : ∀ P : minimalPrimes A, ∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (pointWeight (A ⧸ P.1) d t))
    (hz : ∀ P : minimalPrimes A, Tendsto (normalizedMass (A ⧸ P.1) d) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (pointWeight A d t)) ∧
      Tendsto (normalizedMass A d) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  letI := (minimalPrimes.finite_of_isNoetherianRing A).fintype
  apply zero_mass_of_finite_closed_cover A (fun P : minimalPrimes A => P.1) _ d hs hz
  intro m
  obtain ⟨P, hP, hPm⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A)) (J := m.asIdeal) bot_le
  exact ⟨⟨P, hP⟩, hPm⟩

end ProfiniteDomain.TwoComponentMass
