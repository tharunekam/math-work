import ExponentialMinimum

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace WastlundAdaptiveRace

open WastlundExponentialMinimum

variable {ι J : Type*} [Fintype ι] [Fintype J]

abbrev Board (ι J : Type*) := J → ℝ × (ι → ℝ)

def observations (v : Board ι J) : J → ℝ := fun j => firstTime (v j)

def wins (c : J) (v : Board ι J) : Prop := ∀ i, (v c).1 < (v c).2 i

theorem measurableObs : Measurable (observations (ι := ι) (J := J)) :=
  measurable_pi_iff.mpr fun j => measurableTime.comp (measurable_pi_apply j)

theorem measurableWin (c : J) : MeasurableSet {v : Board ι J | wins c v} := by
  unfold wins
  simp_rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt
    (measurable_fst.comp (measurable_pi_apply c))
    ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_pi_apply c)))

abbrev boardLaw (J : Type*) [Fintype J] (a : ℝ) (r : ι → ℝ) : Measure (Board ι J) :=
  Measure.pi fun _ => raceLaw a r

/-- Restricting the full clock board to one column's designated winner
multiplies the law of the entire vector of observed minima by its rate share. -/
theorem vectorWinner (a : ℝ) (ha : 0 < a) (r : ι → ℝ) (hr : ∀ i, 0 < r i) (c : J) :
    ((boardLaw J a r).restrict {v | wins c v}).map observations =
      ENNReal.ofReal (a/(a+∑ i, r i)) • (boardLaw J a r).map observations := by
  classical
  letI : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  letI (i : ι) : IsProbabilityMeasure (expMeasure (r i)) := isProbabilityMeasure_expMeasure (hr i)
  let W (j : J) : Set (ℝ × (ι → ℝ)) := if j = c then {p | ∀ i, p.1 < p.2 i} else univ
  have setEq : {v : Board ι J | wins c v} = univ.pi W := by
    ext v
    change wins c v ↔ ∀ j ∈ (univ : Set J), v j ∈ W j
    constructor
    · intro hw j _
      by_cases hj : j = c
      · simpa [W, hj, wins] using hw
      · simp [W, hj]
    · intro h
      simpa [W, wins] using h c (mem_univ _)
  change ((Measure.pi fun _ : J => raceLaw a r).restrict _).map (fun v j => firstTime (v j)) =
    _ • (Measure.pi fun _ : J => raceLaw a r).map (fun v j => firstTime (v j))
  rw [setEq, Measure.restrict_pi_pi, Measure.pi_map_pi (fun _ => measurableTime.aemeasurable),
    Measure.pi_map_pi (fun _ => measurableTime.aemeasurable)]
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
  have per (j : J) : (((raceLaw a r).restrict (W j)).map firstTime) (s j) =
      (if j = c then ENNReal.ofReal (a/(a+∑ i, r i)) else 1) *
        ((raceLaw a r).map firstTime) (s j) := by
    by_cases hj : j = c
    · simp only [W, if_pos hj, winningTime a ha r hr, Measure.smul_apply, smul_eq_mul]
    · simp [W, hj]
  calc
    _ = (∏ j : J, if j = c then ENNReal.ofReal (a/(a+∑ i, r i)) else 1) *
        ∏ j : J, ((raceLaw a r).map firstTime) (s j) := by simp
    _ = _ := (Finset.prod_mul_distrib).symm
    _ = _ := Finset.prod_congr rfl fun j _ => (per j).symm


theorem vectorEvent (a : ℝ) (ha : 0 < a) (r : ι → ℝ) (hr : ∀ i, 0 < r i) (c : J)
    (A : Set (J → ℝ)) (hA : MeasurableSet A) :
    boardLaw J a r (observations ⁻¹' A ∩ {v | wins c v}) =
      ENNReal.ofReal (a/(a+∑ i, r i)) * boardLaw J a r (observations ⁻¹' A) := by
  have h := congrArg (fun m : Measure (J → ℝ) => m A) (vectorWinner a ha r hr c)
  simpa only [Measure.map_apply measurableObs hA, Measure.restrict_apply (measurableObs hA),
    Measure.smul_apply, smul_eq_mul] using h

theorem markedBackground {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (a : ℝ) (ha : 0 < a) (r : ι → ℝ) (hr : ∀ i, 0 < r i) (c : J)
    (A : Set (Z × (J → ℝ))) (hA : MeasurableSet A) :
    (μ.prod (boardLaw J a r))
      ({p | (p.1, observations p.2) ∈ A} ∩ {p | wins c p.2}) =
      ENNReal.ofReal (a/(a+∑ i, r i)) *
        (μ.prod (boardLaw J a r)) {p | (p.1, observations p.2) ∈ A} := by
  classical
  letI : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  letI (i : ι) : IsProbabilityMeasure (expMeasure (r i)) := isProbabilityMeasure_expMeasure (hr i)
  have hsel : MeasurableSet {p : Z × Board ι J | (p.1, observations p.2) ∈ A} :=
    hA.preimage (measurable_fst.prodMk (measurableObs.comp measurable_snd))
  have hw : MeasurableSet {p : Z × Board ι J | wins c p.2} :=
    (measurableWin c).preimage measurable_snd
  rw [Measure.prod_apply (hsel.inter hw), Measure.prod_apply hsel,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro y
  exact vectorEvent a ha r hr c (Prod.mk y ⁻¹' A)
    (hA.preimage (measurable_const.prodMk measurable_id))

/-- The added column may depend on all observed minima and the known rows. -/
theorem selectedWinner {Z : Type*} [MeasurableSpace Z] [MeasurableSpace J]
    [MeasurableSingletonClass J] (μ : Measure Z)
    (a : ℝ) (ha : 0 < a) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (select : Z × (J → ℝ) → J) (hselect : Measurable select)
    (A : Set (Z × (J → ℝ))) (hA : MeasurableSet A) :
    (μ.prod (boardLaw J a r))
      {p | (p.1, observations p.2) ∈ A ∧ wins (select (p.1, observations p.2)) p.2} =
      ENNReal.ofReal (a/(a+∑ i, r i)) *
        (μ.prod (boardLaw J a r)) {p | (p.1, observations p.2) ∈ A} := by
  classical
  let obs (p : Z × Board ι J) := (p.1, observations p.2)
  have hm : Measurable obs := measurable_fst.prodMk (measurableObs.comp measurable_snd)
  let S (c : J) := A ∩ select ⁻¹' {c}
  have hs (c : J) : MeasurableSet (S c) := hA.inter (hselect (measurableSet_singleton c))
  let B (c : J) := obs ⁻¹' S c
  let D (c : J) := B c ∩ {p | wins c p.2}
  have hb (c : J) : MeasurableSet (B c) := hm (hs c)
  have hd (c : J) : MeasurableSet (D c) := (hb c).inter ((measurableWin c).preimage measurable_snd)
  have db : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p hi hj
    exact hij (hi.2.symm.trans hj.2)
  have dd : Pairwise (fun i j => Disjoint (D i) (D j)) := fun i j hij =>
    (db hij).mono inter_subset_left inter_subset_left
  have eqB : {p | (p.1, observations p.2) ∈ A} = ⋃ c, B c := by
    ext p
    simp [B, S, obs]
  have eqD : {p | (p.1, observations p.2) ∈ A ∧ wins (select (p.1, observations p.2)) p.2} =
      ⋃ c, D c := by
    ext p
    simp [D, B, S, obs]
  rw [eqD, eqB, measure_iUnion dd hd, measure_iUnion db hb, tsum_fintype, tsum_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => markedBackground μ a ha r hr c (S c) (hs c)


/-- Completely observed test functions may weight the selected winning event. -/
theorem selectedLaw {Z : Type*} [MeasurableSpace Z] [MeasurableSpace J]
    [MeasurableSingletonClass J] (μ : Measure Z)
    (a : ℝ) (ha : 0 < a) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (select : Z × (J → ℝ) → J) (hselect : Measurable select) :
    (((μ.prod (boardLaw J a r)).restrict
      {p | wins (select (p.1, observations p.2)) p.2}).map
        (fun p => (p.1, observations p.2))) =
      ENNReal.ofReal (a/(a+∑ i, r i)) •
        (μ.prod (boardLaw J a r)).map (fun p => (p.1, observations p.2)) := by
  have ho : Measurable (fun p : Z × Board ι J => (p.1, observations p.2)) :=
    measurable_fst.prodMk (measurableObs.comp measurable_snd)
  ext A hA
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply ho hA, Measure.map_apply ho hA,
    Measure.restrict_apply (ho hA)]
  exact selectedWinner μ a ha r hr select hselect A hA

end WastlundAdaptiveRace
