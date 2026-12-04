import GhostDeletedSupports
import GhostBoardRegroup
import GhostBoardObservable

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace WastlundGhostDeletedColumnLaw
open WastlundGhostBoardRegroup WastlundGhostDeletedSupports WastlundGhostBoardObservable
open WastlundGhostStatistic WastlundGhostSwitch WastlundExponentialMinimum

variable {m n : ℕ}

/-- Forget a physical column, ordinary and distinguished clocks together. -/
def drop (b : Fin (n+1)) (v : Columns m (n+1)) : Columns m n := fun j => v (b.succAbove j)

theorem law (b : Fin (n+1)) {h : ℝ} (hh : 0<h) :
    MeasurePreserving (@drop m n b) (columnLaw m (n+1) h) (columnLaw m n h) := by
  letI : IsProbabilityMeasure (expMeasure h) := isProbabilityMeasure_expMeasure hh
  letI : IsProbabilityMeasure (expMeasure (1:ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let μ := raceLaw h (fun _ : Fin m => (1:ℝ))
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) b
  have hp : MeasurePreserving Prod.snd (μ.prod (Measure.pi fun _ : Fin n => μ))
      (Measure.pi fun _ : Fin n => μ) := measurePreserving_snd
  exact hp.comp he

theorem observable (j : ℕ) (b : Fin (n+1)) (v : Columns m (n+1)) (z : ℂ) (d : ℕ) :
    recorded (small (R:=Fin m) j univ b) (fun r c => (v c).2 r) (fun c => (v c).1) z d =
    recorded (family (R:=Fin m) j (univ : Set (Fin n)))
      (fun r c => (drop b v c).2 r) (fun c => (drop b v c).1) z d := by
  rw [← imageSmall (R:=Fin m) j b]
  exact recorded_eq _ _ _ _ _ _

theorem integral (j : ℕ) (b : Fin (n+1)) {h : ℝ} (hh : 0<h) (z : ℂ) (d : ℕ) :
    (∫ v : Columns m (n+1), recorded (small (R:=Fin m) j univ b)
      (fun r c => (v c).2 r) (fun c => (v c).1) z d ∂columnLaw m (n+1) h) =
    ∫ v : Columns m n, recorded (family (R:=Fin m) j univ)
      (fun r c => (v c).2 r) (fun c => (v c).1) z d ∂columnLaw m n h := by
  let Y := fun v : Columns m n => recorded (family (R:=Fin m) j univ)
    (fun r c => (v c).2 r) (fun c => (v c).1) z d
  have hY : Measurable Y := jointRecorded
    (fun r c => (measurable_pi_apply r).comp (measurable_snd.comp (measurable_pi_apply c)))
    (fun c => measurable_fst.comp (measurable_pi_apply c)) _ _ _
  have hp := law (m:=m) b hh
  simp_rw [observable j b]
  change (∫ v, Y (drop b v) ∂columnLaw m (n+1) h) = ∫ v, Y v ∂columnLaw m n h
  calc
    _ = ∫ v, Y v ∂(columnLaw m (n+1) h).map (drop b) :=
      (integral_map hp.measurable.aemeasurable hY.aestronglyMeasurable).symm
    _ = _ := by rw [hp.map_eq]

end WastlundGhostDeletedColumnLaw
