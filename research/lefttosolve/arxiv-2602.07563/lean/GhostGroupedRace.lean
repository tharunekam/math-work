import GhostRaceIntegrability
import GhostPhysicalRaceFraction

noncomputable section
open Set MeasureTheory
open scoped Classical BigOperators
namespace WastlundGhostGroupedRace
open WastlundGhostDeletion WastlundGhostSwitch WastlundGhostStatistic WastlundGhostMixed
open WastlundGhostFixedRace WastlundAdaptiveRace WastlundGhostRacePartition
open WastlundGhostRaceDecomposition WastlundGhostRaceIntegrability
open WastlundGhostActualWinner WastlundGhostRaceRegularity

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
variable [MeasurableSpace C] [MeasurableSingletonClass C]

/-- Grouping by the old count makes the number of competing ordinary clocks
constant and permits exact summation over old supports. -/
theorem group (k : ℕ) (b : C) (z : ℂ) (d : ℕ) (a : ℝ) (ha : 0 < a)
    (fit : k < Fintype.card R)
    (smallNonempty : (small (R:=R) k univ b).Nonempty)
    (largeNonempty : (family (R:=R) (k+1) (univ : Set C)).Nonempty)
    (integ : ∀ d,Integrable (price (family (R:=R) (k+1) (univ : Set C)) z d)
      (boardLaw C a (fun _ : R => 1))) :
    let F := small (R:=R) k univ b
    let H := family (R:=R) (k+1) (univ : Set C)
    let μ := boardLaw C a (fun _ : R => 1)
    let B := ((Fintype.card R-k+d : ℕ):ℝ)
    (∫ v, incLevel F H z d v ∂μ) = (a/(B+a)) • ∫ v, mixture F H z d v ∂μ := by
  let F := small (R:=R) k univ b
  let H := family (R:=R) (k+1) (univ : Set C)
  let μ := boardLaw C a (fun _ : R => 1)
  let B := ((Fintype.card R-k+d : ℕ):ℝ)
  have hsum : (fun v => ∑ p ∈ level F d,raw p F H z v) =ᵐ[μ] mixture F H z d := by
    filter_upwards [simultaneous (R:=R) (C:=C) a ha] with v hv
    obtain ⟨p,hp⟩ := hv _ smallNonempty
    obtain ⟨s,hs⟩ := hv _ largeNonempty
    exact (sums k b z d v p s hp hs).1
  change (∫ v, ∑ p ∈ level F d, increment p F H z v ∂μ) = (a/(B+a)) • ∫ v, mixture F H z d v ∂μ
  rw [integral_finsetSum _ (fun p _ => incIntegrable μ F H z integ p),
    ← integral_congr_ae hsum, integral_finsetSum _ (fun p _ => rawIntegrable μ F H z integ p),Finset.smul_sum]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have h := (Finset.mem_filter.mp hp).2
  have e := WastlundGhostPhysicalRaceFraction.actual k b p h.1 fit a ha z largeNonempty
  simpa only [h.2,add_comm a,B] using e

theorem integrated (k : ℕ) (b : C) (z : ℂ) (d : ℕ) (a : ℝ) (ha : 0 < a)
    (smallNonempty : (small (R:=R) k univ b).Nonempty)
    (largeNonempty : (family (R:=R) (k+1) (univ : Set C)).Nonempty)
    (integ : ∀ d,Integrable (price (family (R:=R) (k+1) (univ : Set C)) z d)
      (boardLaw C a (fun _ : R => 1))) :
    let F := small (R:=R) k univ b
    let H := family (R:=R) (k+1) (univ : Set C)
    let μ := boardLaw C a (fun _ : R => 1)
    (∫ v,price H z (d+1) v ∂μ) = (∫ v,incLevel F H z d v ∂μ) +
      (∫ v,mixture F H z (d+1) v ∂μ) - ∫ v,incLevel F H z (d+1) v ∂μ := by
  let F := small (R:=R) k univ b
  let H := family (R:=R) (k+1) (univ : Set C)
  let μ := boardLaw C a (fun _ : R => 1)
  have hb : ∀ᵐ v ∂μ, price H z (d+1) v=
      incLevel F H z d v+mixture F H z (d+1) v-incLevel F H z (d+1) v ∧
      (∑ q ∈ level F (d+1),raw q F H z v) = mixture F H z (d+1) v := by
    filter_upwards [regular (R:=R) (C:=C) a ha] with v hv
    obtain ⟨hx,hw,_,hu⟩ := hv
    obtain ⟨p,hp⟩ := hu _ smallNonempty
    obtain ⟨s,hs⟩ := hu _ largeNonempty
    exact ⟨(balance k b z d v hw hx p s hp hs).1,(sums k b z (d+1) v p s hp hs).1⟩
  have hi : ∀ j,Integrable (incLevel F H z j) μ := fun j => levelIntegrable μ F H z integ j
  have hm : Integrable (mixture F H z (d+1)) μ :=
    (integrable_finsetSum _ (fun q _ => rawIntegrable μ F H z integ q)).congr (hb.mono (fun _ h => h.2))
  change (∫ v,price H z (d+1) v ∂μ) = _
  have esub := integral_sub ((hi d).add hm) (hi (d+1))
  have eadd := integral_add (hi d) hm
  exact (integral_congr_ae (hb.mono (fun _ h => h.1))).trans
    (esub.trans (congrArg (fun v : ℂ => v - ∫ x, incLevel F H z (d+1) x ∂μ) eadd))

end WastlundGhostGroupedRace
