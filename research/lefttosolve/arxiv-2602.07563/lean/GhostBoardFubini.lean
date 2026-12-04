import GhostBoardStages
import GhostBoardRegroup
import GhostRecurrenceLimit

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

namespace WastlundGhostBoardFubini

open WastlundGhostBoardSections WastlundGhostBoardLimit WastlundGhostBoardObservable
open WastlundGhostBoardMoments WastlundExponentialBoard WastlundGhostDisintegration
open WastlundGhostBoardMatchingLimit WastlundGhostBoardRegroup WastlundGhostBoardStages
open WastlundGhostStatistic WastlundGhostStatisticLimit WastlundGhostMixed WastlundGhostMixedLimit
open WastlundGhostRecurrenceLimit WastlundGhostSwitch

variable {m n : ℕ}

theorem productIntegrable {t h : ℝ} (ht : t < 1) (hh : 0 < h) (Y : Raw m n → ℂ)
    (hY : Measurable Y) (hb : ∀ᵐ a ∂boardLaw m n, ∀ x : Fin n → ℝ,
      (∀ c, 0 ≤ x c) → ‖Y (a,x)‖ ≤ Real.exp (t * boardTotal a)) :
    Integrable Y (rawLaw m n h) := by
  letI : IsProbabilityMeasure (expMeasure h) := isProbabilityMeasure_expMeasure hh
  have hm : Measurable (fun a : Board m n => Real.exp (t * boardTotal a)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (measurableTotal m n))
  apply ((board_exp_integrable m n ht).comp_fst (law (Fin n) h)).mono' hY.aestronglyMeasurable
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hY.norm (hm.comp measurable_fst))).2
  filter_upwards [hb] with a ha
  filter_upwards [WastlundGhostClassifier.ae_nonneg (ι := Fin n) hh] with x hx
  exact ha x hx

theorem recordedIntegrable (F : Family m n) (z : ℂ) (d : ℕ) {q h : ℝ}
    (hq : 0 ≤ q) (ht : max z.re 0 * q < 1) (hh : 0 < h) (hcomp : ordinaryCompetitor F q) :
    Integrable (recordedData F z d) (rawLaw m n h) := by
  apply productIntegrable ht hh _ (jointRecorded (fun r c => measurableBoardEntry r c)
    (fun c => (measurable_pi_apply c).comp measurable_snd) F z d)
  filter_upwards [hcomp,ae_nonnegative m n,ae_total_nonnegative m n] with a hC ha hB
  obtain ⟨s,hs,hn,hp⟩ := hC
  intro x hx
  obtain ⟨s',hs',hp'⟩ := feasibleEvery F a s hs hn _ hp univ x
  exact dominated F a x ha hx q _ hq hB ⟨s',hs'.1,hp'⟩ z d

theorem mixedIntegrable (F G : Family m n) (z : ℂ) (d : ℕ) {q h : ℝ}
    (hq : 0 ≤ q) (ht : max z.re 0 * q < 1) (hh : 0 < h)
    (hs : ordinaryCompetitor F q) (hl : ordinaryCompetitor G q) :
    Integrable (mixedData F G z d) (rawLaw m n h) := by
  apply productIntegrable ht hh _ (jointMixed (fun r c => measurableBoardEntry r c)
    (fun c => (measurable_pi_apply c).comp measurable_snd) F G z d)
  filter_upwards [hs,hl,ae_nonnegative m n,ae_total_nonnegative m n] with a hs' hl' ha hB
  obtain ⟨s,hs,hn,hp⟩ := hs'
  obtain ⟨l,hl,hn',hp'⟩ := hl'
  intro x hx
  obtain ⟨s',hs',hb⟩ := feasibleEvery F a s hs hn _ hp univ x
  obtain ⟨l',hl',hb'⟩ := feasibleEvery G a l hl hn' _ hp' univ x
  exact mixedBound F G a x ha hx q _ hq hB ⟨s',hs'.1,hb⟩ ⟨l',hl'.1,hb'⟩ z d

/-- Race-side integration of precisely the observable seen by the small-rate expansion. -/
def columnExpectation (Y : Raw m n → ℂ) (h : ℝ) : ℂ :=
  ∫ v, Y ((regroup m n).symm v) ∂columnLaw m n h

theorem columnScale (d : ℕ) (Y : Raw m n → ℂ) {h : ℝ} (hh : 0 < h)
    (hY : Integrable Y (rawLaw m n h)) :
    (∫ a, current d Y h a ∂boardLaw m n) = scaled d (columnExpectation Y) h := by
  letI : IsProbabilityMeasure (expMeasure h) := isProbabilityMeasure_expMeasure hh
  have hraw : (∫ p, Y p ∂rawLaw m n h) = columnExpectation Y h := by
    simpa only [columnExpectation, MeasurableEquiv.symm_apply_apply] using
      (integralRegroup m n hh (fun v => Y ((regroup m n).symm v)))
  unfold scaled
  rw [← hraw]
  change (∫ a, (h^d)⁻¹ • (∫ x, Y (a,x) ∂law (Fin n) h) ∂boardLaw m n) =
    (h^d)⁻¹ • ∫ p, Y p ∂(boardLaw m n).prod (law (Fin n) h)
  rw [integral_smul, integral_prod Y hY]

theorem recordedColumnLimit (F : Family m n) (z : ℂ) (d : ℕ) {q : ℝ}
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (ht : max z.re 0*q < 1) (hcomp : ordinaryCompetitor F q) :
    Tendsto (scaled d (columnExpectation (recordedData F z d))) (𝓝[>] (0:ℝ))
      (𝓝 (∫ a, cubeSum d (recordedCubes F z d) a ∂boardLaw m n)) := by
  apply (recordedBoardLimit F z d hq hq₁ ht hcomp).congr'
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
  exact hpos.mono fun h hh => columnScale d _ hh (recordedIntegrable F z d hq ht hh hcomp)

theorem mixedColumnLimit (F G : Family m n) (z : ℂ) (d : ℕ) {q : ℝ}
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (ht : max z.re 0*q < 1)
    (hs : ordinaryCompetitor F q) (hl : ordinaryCompetitor G q) :
    Tendsto (scaled d (columnExpectation (mixedData F G z d))) (𝓝[>] (0:ℝ))
      (𝓝 (∫ a, cubeSum d (mixedCubes F G z d) a ∂boardLaw m n)) := by
  apply (mixedBoardLimit F G z d hq hq₁ ht hs hl).congr'
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
  exact hpos.mono fun h hh => columnScale d _ hh (mixedIntegrable F G z d hq ht hh hs hl)

theorem stageRecordedColumns {i k : ℕ} (hi : i ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (S : Set (Fin (n-k+i))) (z : ℂ) (d : ℕ) (hz : ‖z‖ < (m:ℝ)*n/k) :
    let F := family (R:=Fin m) i S
    Tendsto (scaled d (columnExpectation (recordedData F z d))) (𝓝[>] (0:ℝ))
      (𝓝 (∫ a, cubeSum d (recordedCubes F z d) a ∂boardLaw m (n-k+i))) :=
  recordedColumnLimit _ z d (ratio_nonnegative _ _ _) (ratio_le_one (hi.trans hm))
    (stageTilt hi hm hn z hz) (fullCompetitor (hi.trans hm) (by omega) S)

theorem stageMixedColumns {i k : ℕ} (hi : i+1 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (S T : Set (Fin (n-k+i+1))) (b : Fin (n-k+i+1)) (z : ℂ) (d : ℕ)
    (hz : ‖z‖ < (m:ℝ)*n/k) :
    let F := small (R:=Fin m) i S b
    let G := family (R:=Fin m) (i+1) T
    Tendsto (scaled d (columnExpectation (mixedData F G z d))) (𝓝[>] (0:ℝ))
      (𝓝 (∫ a, cubeSum d (mixedCubes F G z d) a ∂boardLaw m (n-k+i+1))) :=
  mixedColumnLimit _ _ z d (ratio_nonnegative _ _ _) (ratio_le_one (hi.trans hm))
    (stageTilt hi hm hn z hz) (deletedCompetitor (hi.trans hm) (by omega) S b)
    (fullCompetitor (hi.trans hm) (by omega) T)

end WastlundGhostBoardFubini
