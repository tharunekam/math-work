import ExponentialRace

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace WastlundExponentialMinimum

variable {ι : Type*} [Fintype ι]

def firstTime (p : ℝ × (ι → ℝ)) : ℝ :=
  Finset.univ.inf' ⟨none, Finset.mem_univ _⟩ (fun i : Option ι => i.elim p.1 p.2)

theorem lt_firstTime (p : ℝ × (ι → ℝ)) (x : ℝ) :
    x < firstTime p ↔ x < p.1 ∧ ∀ i, x < p.2 i := by
  classical
  refine (Finset.lt_inf'_iff (s := (Finset.univ : Finset (Option ι)))
    (f := fun i => i.elim p.1 p.2) (a := x) ⟨none, Finset.mem_univ _⟩).trans ?_
  constructor
  · intro h
    exact ⟨h none (Finset.mem_univ _), fun i => h (some i) (Finset.mem_univ _)⟩
  · rintro ⟨h₀, h⟩ i _
    cases i with
    | none => exact h₀
    | some i => exact h i

theorem measurableTime : Measurable (firstTime (ι := ι)) := by
  classical
  apply measurable_of_Ioi
  intro x
  have h : firstTime (ι := ι) ⁻¹' Ioi x = {p | x < p.1} ∩ {p | ∀ i, x < p.2 i} := by
    ext p
    exact lt_firstTime p x
  rw [h]
  refine (measurableSet_lt measurable_const measurable_fst).inter ?_
  simp_rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
    ((measurable_pi_apply i).comp measurable_snd)

abbrev raceLaw (a : ℝ) (r : ι → ℝ) : Measure (ℝ × (ι → ℝ)) :=
  (expMeasure a).prod (Measure.pi fun i => expMeasure (r i))

theorem law (a : ℝ) (ha : 0 < a) (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    (raceLaw a r).map firstTime = expMeasure (a+∑ i, r i) := by
  classical
  letI : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  letI (i : ι) : IsProbabilityMeasure (expMeasure (r i)) := isProbabilityMeasure_expMeasure (hr i)
  have ht : 0 < a + ∑ i, r i := add_pos_of_pos_of_nonneg ha (Finset.sum_nonneg fun i _ => (hr i).le)
  letI : IsProbabilityMeasure (expMeasure (a + ∑ i, r i)) := isProbabilityMeasure_expMeasure ht
  let μ := (raceLaw a r).map firstTime
  let ν := expMeasure (a + ∑ i, r i)
  letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map measurableTime.aemeasurable
  have tail (x : ℝ) (hx : 0 ≤ x) : μ (Ioi x) = ν (Ioi x) := by
    change ((raceLaw a r).map firstTime) (Ioi x) = (expMeasure _) (Ioi x)
    rw [Measure.map_apply measurableTime measurableSet_Ioi]
    have h : firstTime (ι := ι) ⁻¹' Ioi x =
        (Ioi x) ×ˢ {v : ι → ℝ | ∀ i, x < v i} := by
      ext p
      exact lt_firstTime p x
    rw [h, raceLaw, Measure.prod_prod, WastlundExponentialRace.tail ha hx,
      WastlundExponentialRace.survive r hr hx, WastlundExponentialRace.tail ht hx,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
  have allTail (x : ℝ) : μ (Ioi x) = ν (Ioi x) := by
    by_cases hx : 0 ≤ x
    · exact tail x hx
    have h0 : ν (Ioi 0) = 1 := by simpa [ν] using WastlundExponentialRace.tail ht (le_refl (0:ℝ))
    have sub : Ioi (0:ℝ) ⊆ Ioi x := Ioi_subset_Ioi (le_of_not_ge hx)
    have hm0 : μ (Ioi 0) = 1 := (tail 0 (le_refl _)).trans h0
    have hm : μ (Ioi x) = 1 := le_antisymm prob_le_one (hm0.ge.trans (measure_mono sub))
    have hn : ν (Ioi x) = 1 := le_antisymm prob_le_one (h0.ge.trans (measure_mono sub))
    exact hm.trans hn.symm
  apply Measure.ext_of_Iic
  intro x
  change μ (Iic x) = ν (Iic x)
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top μ _),
    measure_compl measurableSet_Ioi (measure_ne_top ν _), allTail]
  simp

theorem winningTime (a : ℝ) (ha : 0 < a) (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    ((raceLaw a r).restrict {p | ∀ i, p.1 < p.2 i}).map firstTime =
      ENNReal.ofReal (a/(a+∑ i, r i)) • (raceLaw a r).map firstTime := by
  classical
  rw [law a ha r hr]
  ext s hs
  rw [Measure.map_apply measurableTime hs, Measure.restrict_apply (measurableTime hs), Measure.smul_apply]
  have he : (firstTime ⁻¹' s) ∩ {p : ℝ × (ι → ℝ) | ∀ i, p.1 < p.2 i} =
      {p | p.1 ∈ s ∧ ∀ i, p.1 < p.2 i} := by
    ext p
    by_cases hw : ∀ i, p.1 < p.2 i
    · have ht : firstTime p = p.1 := by
        apply le_antisymm
        · exact Finset.inf'_le _ (Finset.mem_univ (none : Option ι))
        · apply Finset.le_inf'
          intro i _
          cases i with
          | none => exact le_refl _
          | some i => exact (hw i).le
      simp [hw, ht]
    · simp [hw]
  rw [he]
  exact WastlundExponentialRace.winner a ha r hr s hs

theorem sliceWinner (a : ℝ) (ha : 0 < a) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (s : Set ℝ) (hs : MeasurableSet s) :
    raceLaw a r {p | firstTime p ∈ s ∧ ∀ i, p.1 < p.2 i} =
      ENNReal.ofReal (a/(a+∑ i, r i)) * raceLaw a r (firstTime ⁻¹' s) := by
  have h := congrArg (fun m : Measure ℝ => m s) (winningTime a ha r hr)
  change raceLaw a r ((firstTime ⁻¹' s) ∩ {p | ∀ i, p.1 < p.2 i}) = _
  simpa only [Measure.map_apply measurableTime hs, Measure.restrict_apply (measurableTime hs),
    Measure.smul_apply, smul_eq_mul] using h

/-- A column's hidden winner retains its rate fraction on every event read
from its minimum and independent background data, including other columns. -/
theorem backgroundWinner {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (a : ℝ) (ha : 0 < a) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (A : Set (Z × ℝ)) (hA : MeasurableSet A) :
    (μ.prod (raceLaw a r)) {p | (p.1,firstTime p.2) ∈ A ∧ ∀ i, p.2.1 < p.2.2 i} =
      ENNReal.ofReal (a/(a+∑ i, r i)) *
        (μ.prod (raceLaw a r)) {p | (p.1,firstTime p.2) ∈ A} := by
  classical
  letI : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  letI (i : ι) : IsProbabilityMeasure (expMeasure (r i)) := isProbabilityMeasure_expMeasure (hr i)
  have hsel : MeasurableSet {p : Z × (ℝ × (ι → ℝ)) | (p.1, firstTime p.2) ∈ A} :=
    hA.preimage (measurable_fst.prodMk (measurableTime.comp measurable_snd))
  have hw : MeasurableSet {p : Z × (ℝ × (ι → ℝ)) | ∀ i, p.2.1 < p.2.2 i} := by
    simp_rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt (measurable_fst.comp measurable_snd)
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
  change (μ.prod (raceLaw a r)) ({p | (p.1, firstTime p.2) ∈ A} ∩ {p | ∀ i, p.2.1 < p.2.2 i}) = _
  rw [Measure.prod_apply (hsel.inter hw), Measure.prod_apply hsel, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro y
  have hs : MeasurableSet (Prod.mk y ⁻¹' A) := hA.preimage (measurable_const.prodMk measurable_id)
  exact sliceWinner a ha r hr (Prod.mk y ⁻¹' A) hs

end WastlundExponentialMinimum
