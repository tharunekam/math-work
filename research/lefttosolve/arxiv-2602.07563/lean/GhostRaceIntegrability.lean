import GhostRaceDecomposition
import GhostBoardProduct

noncomputable section
open Set MeasureTheory
open scoped Classical BigOperators
namespace WastlundGhostRaceIntegrability
open WastlundGhostDeletion WastlundGhostSwitch WastlundGhostStatistic WastlundGhostMixed
open WastlundGhostFixedRace WastlundAdaptiveRace WastlundGhostRacePartition
open WastlundGhostRaceDecomposition WastlundGhostBoardObservable WastlundGhostBoardRegroup
open WastlundGhostBoardMatchingLimit WastlundGhostBoardFubini

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

abbrev price (H : Set (P (R:=R) (C:=C))) (z : ℂ) (d : ℕ) (v : Board R C) :=
  recorded H (fun r j => (v j).2 r) (fun j => (v j).1) z d

abbrev mixture (F H : Set (P (R:=R) (C:=C))) (z : ℂ) (d : ℕ) (v : Board R C) :=
  mixed F H (fun r j => (v j).2 r) (fun j => (v j).1) z d

theorem endpointEvent (F : Set (P (R:=R) (C:=C))) (p : P) :
    MeasurableSet {v : Board R C | best F (fun r j => (v j).2 r) (fun j => (v j).1) p} :=
  jointBest (fun r c => (measurable_pi_apply r).comp (measurable_snd.comp (measurable_pi_apply c)))
    (fun c => measurable_fst.comp (measurable_pi_apply c)) F p

theorem rawIntegrable (μ : Measure (Board R C)) (F H : Set (P (R:=R) (C:=C))) (z : ℂ)
    (hi : ∀ d,Integrable (price H z d) μ) (p : P (R:=R) (C:=C)) : Integrable (raw p F H z) μ := by
  have hf : Integrable (fun v : Board R C => fullValue H (fun r j => (v j).2 r) (fun j => (v j).1) z) μ :=
    integrable_finsetSum _ fun d _ => hi d
  exact hf.indicator (endpointEvent F p)

theorem incIntegrable (μ : Measure (Board R C)) (F H : Set (P (R:=R) (C:=C))) (z : ℂ)
    (hi : ∀ d,Integrable (price H z d) μ) (p : P (R:=R) (C:=C)) : Integrable (increment p F H z) μ :=
  (hi ((ghostColumns p).card+1)).indicator (endpointEvent F p)

theorem levelIntegrable (μ : Measure (Board R C)) (F H : Set (P (R:=R) (C:=C))) (z : ℂ)
    (hi : ∀ d,Integrable (price H z d) μ) (d : ℕ) : Integrable (incLevel F H z d) μ :=
  integrable_finsetSum _ fun p _ => incIntegrable μ F H z hi p

theorem actualPrice {m n : ℕ} (F : WastlundGhostBoardMatchingLimit.Family m n) (z : ℂ)
    (d : ℕ) {q h : ℝ} (hq : 0 ≤ q) (ht : max z.re 0 * q < 1) (hh : 0 < h)
    (hc : WastlundGhostBoardMatchingLimit.ordinaryCompetitor F q) :
    Integrable (price F z d) (columnLaw m n h) := by
  have e := MeasurePreserving.symm (regroup m n) (regroupLaw m n hh)
  have hi := recordedIntegrable F z d hq ht hh hc
  have transported := (e.integrable_comp_emb (regroup m n).symm.measurableEmbedding).mpr hi
  change Integrable (recordedData F z d ∘ (regroup m n).symm) (columnLaw m n h)
  exact transported

end WastlundGhostRaceIntegrability
