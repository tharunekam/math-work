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
  simp_rw [per]
  rw [Finset.prod_mul_distrib]
  simp

end WastlundAdaptiveRace
