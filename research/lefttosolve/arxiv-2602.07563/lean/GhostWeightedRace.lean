import GhostBoardRace

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace WastlundGhostWeightedRace
open WastlundAdaptiveRace WastlundGhostBoardRace

variable {R C : Type*} [Fintype R] [Fintype C]

def info (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G]
    (v : Board R C) : Background U G × (Outside G → ℝ) :=
  ((reveal U G v).1,observations (reveal U G v).2)

theorem measurableInfo (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G] :
    Measurable (info U G) := by
  have hm := (splitBoard U G (1:ℝ) zero_lt_one).measurable
  exact (measurable_fst.comp hm).prodMk (measurableObs.comp (measurable_snd.comp hm))

theorem observedLaw (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G]
    [MeasurableSpace (Outside G)] [MeasurableSingletonClass (Outside G)] (a : ℝ) (ha : 0<a)
    (choose : Background U G × (Outside G → ℝ) → Outside G) (hc : Measurable choose) :
    ((boardLaw C a (fun _ : R => 1)).restrict
      {v | wins (choose (info U G v)) (reveal U G v).2}).map (info U G) =
    ENNReal.ofReal (a/(a+Fintype.card (Outside U))) •
      (boardLaw C a (fun _ : R => 1)).map (info U G) := by
  ext A hA
  have hi := measurableInfo U G
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply hi hA,
    Measure.map_apply hi hA,Measure.restrict_apply (hi hA)]
  exact selectedOriginal U G a ha choose hc A hA

theorem weighted (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G]
    [MeasurableSpace (Outside G)] [MeasurableSingletonClass (Outside G)] (a : ℝ) (ha : 0<a)
    (choose : Background U G × (Outside G → ℝ) → Outside G) (hc : Measurable choose)
    (f : Background U G × (Outside G → ℝ) → ℂ) (hf : Measurable f) :
    (∫ v in {v | wins (choose (info U G v)) (reveal U G v).2}, f (info U G v)
      ∂boardLaw C a (fun _ : R => 1)) =
      (a/(a+Fintype.card (Outside U))) •
        ∫ v, f (info U G v) ∂boardLaw C a (fun _ : R => 1) := by
  have hi := measurableInfo U G
  rw [← integral_map hi.aemeasurable hf.aestronglyMeasurable,
    observedLaw U G a ha choose hc,integral_smul_measure,
    ENNReal.toReal_ofReal (div_nonneg ha.le (by positivity)),
    integral_map hi.aemeasurable hf.aestronglyMeasurable]

end WastlundGhostWeightedRace
