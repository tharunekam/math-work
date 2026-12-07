import GhostFixedRace
import GhostPhysicalClockCount

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace WastlundGhostPhysicalRaceFraction
open WastlundGhostPhysical WastlundGhostDeletion WastlundGhostSwitch WastlundGhostStatistic
open WastlundGhostEdge WastlundGhostOutsideEdge WastlundGhostClockChoice WastlundGhostRowCounts
open WastlundGhostBoardRace WastlundGhostFixedRace WastlundAdaptiveRace

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
variable [MeasurableSpace C] [MeasurableSingletonClass C]

/-- The exact positive-rate marked physical contribution for an arbitrary
feasible old support. Its rate fraction depends only on the old ghost count. -/
theorem actual (k : ℕ) (b : C) (p : Finset (Edge R C)) (hp : p ∈ small k univ b)
    (hfit : k < Fintype.card R) (a : ℝ) (ha : 0 < a) (z : ℂ)
    (large : (family (k+1) (univ : Set C) : Set (Finset (Edge R C))).Nonempty) :
    (∫ v, increment p (small k univ b) (family (k+1) univ) z v ∂boardLaw C a (fun _ : R => 1)) =
      (a/(a+((Fintype.card R-k+(ghostColumns p).card:ℕ):ℝ))) •
      ∫ v, raw p (small k univ b) (family (k+1) univ) z v ∂boardLaw C a (fun _ : R => 1) := by
  classical
  have hc0 := clockCount p hp.1.1 (hp.1.2.1.le.trans hfit.le)
  have hc := hc0.trans (congrArg (fun q : ℕ => Fintype.card R - q + (ghostColumns p).card) hp.1.2.1)
  have pos : 0 < Fintype.card (Outside (occupied p hp.1.1)) := by omega
  let r₀ := Classical.choice (Fintype.card_pos_iff.mp pos)
  have he := race (occupied p hp.1.1) (ghostUsed p hp.1.1) r₀ k b p hp
    (rangeUsed p hp.1.1) a ha z large
  rw [hc] at he
  exact he

end WastlundGhostPhysicalRaceFraction
