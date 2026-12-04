module

public import PrimeIdealMass

@[expose] public section

namespace ProfiniteDomain.NumberFieldClosedPointMass

open Filter Topology IsDedekindDomain

/-- The height-one and maximal spectra of the ring of integers coincide. -/
noncomputable def heightOneEquivMaximal (K : Type) [Field K] [NumberField K] :
    HeightOneSpectrum (NumberField.RingOfIntegers K) ≃
      MaximalSpectrum (NumberField.RingOfIntegers K) :=
  HeightOneSpectrum.equivMaximalSpectrum (NumberField.RingOfIntegers.not_isField K)

/-- The actual finite residue-field cardinal is used in the closed-point weight.
At a maximal ideal, the residue field is the quotient ring itself. -/
noncomputable def residueWeight (K : Type) [Field K] [NumberField K]
    (t : ℝ) (p : MaximalSpectrum (NumberField.RingOfIntegers K)) : ℝ :=
  (Nat.card (NumberField.RingOfIntegers K ⧸ p.asIdeal) : ℝ) ^ (-(t + 1))

theorem residueWeight_heightOne (K : Type) [Field K] [NumberField K]
    (t : ℝ) (p : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    residueWeight K t (heightOneEquivMaximal K p) =
      ProfiniteDomain.PrimeIdealMass.primeWeight K t p := by
  rfl

theorem residueWeight_small (K : Type) [Field K] [NumberField K]
    (t : ℝ) (ht : 0 < t) (p : MaximalSpectrum (NumberField.RingOfIntegers K)) :
    0 ≤ residueWeight K t p ∧ residueWeight K t p ≤ 1 / 2 := by
  obtain ⟨v, rfl⟩ := (heightOneEquivMaximal K).surjective p
  simpa only [residueWeight_heightOne] using
    ProfiniteDomain.PrimeIdealMass.primeWeight_small K t ht v

theorem residueWeight_summable (K : Type) [Field K] [NumberField K]
    (t : ℝ) (ht : 0 < t) : Summable (residueWeight K t) := by
  apply (heightOneEquivMaximal K).summable_iff.mp
  simpa only [Function.comp_def, residueWeight_heightOne] using
    ProfiniteDomain.PrimeIdealMass.primeWeight_summable K t ht

theorem tsum_residueWeight_eq (K : Type) [Field K] [NumberField K] (t : ℝ) :
    (∑' p : MaximalSpectrum (NumberField.RingOfIntegers K), residueWeight K t p) =
      ∑' p : HeightOneSpectrum (NumberField.RingOfIntegers K),
        ProfiniteDomain.PrimeIdealMass.primeWeight K t p := by
  simpa only [residueWeight_heightOne] using
    ((heightOneEquivMaximal K).tsum_eq (residueWeight K t)).symm

/-- Every number field has logarithmic closed-point mass one, indexed by its actual
maximal ideals and weighted by cardinalities of their finite residue fields. -/
theorem maximal_mass_order_one (K : Type) [Field K] [NumberField K] :
    Tendsto (fun t : ℝ =>
      (∑' p : MaximalSpectrum (NumberField.RingOfIntegers K), residueWeight K t p) /
        Real.log (1 / t)) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  simpa only [tsum_residueWeight_eq] using
    ProfiniteDomain.PrimeIdealMass.primeIdeal_mass_order_one K

/-- Any fixed finite family of closed points has zero normalized logarithmic mass. -/
theorem finite_residue_mass_tendsto_zero (K : Type) [Field K] [NumberField K]
    (S : Finset (MaximalSpectrum (NumberField.RingOfIntegers K))) :
    Tendsto (fun t : ℝ =>
      (∑ p ∈ S, residueWeight K t p) / Real.log (1 / t))
      (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
  have hl : Tendsto (fun t : ℝ => Real.log (1 / t)) (𝓝[>] 0) atTop := by
    simpa only [one_div, Real.log_inv, Function.comp_def] using
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hd : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < Real.log (1 / t) :=
    hl.eventually (eventually_gt_atTop 0)
  have hbound (t : ℝ) (ht : 0 < t) :
      (∑ p ∈ S, residueWeight K t p) ≤ (S.card : ℝ) * (1 / 2) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum fun p (_ : p ∈ S) => (residueWeight_small K t ht p).2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun t : ℝ => ((S.card : ℝ) * (1 / 2)) / Real.log (1 / t))
      (𝓝[>] 0) (𝓝 0) from tendsto_const_nhds.div_atTop hl) ?_ ?_
  · filter_upwards [ht, hd] with t ht hd
    exact div_nonneg (Finset.sum_nonneg fun p _ => (residueWeight_small K t ht p).1) hd.le
  · filter_upwards [ht, hd] with t ht hd
    exact div_le_div_of_nonneg_right (hbound t ht) hd.le

/-- Deleting finitely many maximal ideals does not change the logarithmic mass. -/
theorem maximal_mass_remove_finset (K : Type) [Field K] [NumberField K]
    (S : Finset (MaximalSpectrum (NumberField.RingOfIntegers K))) :
    Tendsto (fun t : ℝ =>
      (∑' p : {p : MaximalSpectrum (NumberField.RingOfIntegers K) // p ∉ S},
        residueWeight K t p.1) / Real.log (1 / t))
      (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  have h := (maximal_mass_order_one K).sub (finite_residue_mass_tendsto_zero K S)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hsplit := (residueWeight_summable K t ht).sum_add_tsum_subtype_compl S
  simp only [Pi.sub_apply, ← hsplit, add_div, add_sub_cancel_left]

/-- The same finite-removal statement for an arbitrary finite set of closed points. -/
theorem maximal_mass_remove_finite (K : Type) [Field K] [NumberField K]
    (S : Set (MaximalSpectrum (NumberField.RingOfIntegers K))) (hS : S.Finite) :
    Tendsto (fun t : ℝ =>
      (∑' p : {p : MaximalSpectrum (NumberField.RingOfIntegers K) // p ∉ S},
        residueWeight K t p.1) / Real.log (1 / t))
      (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  classical
  simpa only [Set.Finite.mem_toFinset] using
    maximal_mass_remove_finset K hS.toFinset

end ProfiniteDomain.NumberFieldClosedPointMass
