import GhostBoardMatchingLimit

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace WastlundGhostColumnAveraging
open WastlundGhostBoardLimit WastlundGhostBoardSections WastlundGhostBoardMatchingLimit
open WastlundGhostBoardMoments WastlundGhostBoardObservable WastlundGhostTiltMoment
open WastlundGhostStatistic WastlundGhostStatisticLimit WastlundGhostMixedLimit
open WastlundGhostVolume WastlundExponentialBoard

variable {m n : ℕ}
abbrev Vals (m n : ℕ) := Strata m n (Fin n)
def term (V : Vals m n) (S : Finset (Fin n)) (a : Board m n) :=
  ∫ v in cube (↥S) (boardTotal a), V S (a,v)
def avg (V : Vals m n) (S : Finset (Fin n)) :=
  ∫ a, term V S a ∂boardLaw m n

structure Bounds (V : Vals m n) (t : ℝ) : Prop where
  meas : ∀ S, Measurable (V S)
  bound : ∀ᵐ a ∂boardLaw m n, ∀ (S : Finset (Fin n)) (v : S → ℝ),
    v ∈ cube (↥S) (boardTotal a) → ‖V S (a,v)‖ ≤ Real.exp (t*boardTotal a)

theorem recordedBounds (F : Family m n) (z : ℂ) (d : ℕ) {q : ℝ} (hq : 0 ≤ q)
    (hc : ordinaryCompetitor F q) : Bounds (recordedCubes F z d) (max z.re 0*q) := by
  constructor
  · intro S
    exact jointRecorded (fun r c => measurableBoardEntry r c) (jointFill (measurableTotal m n) S) _ z d
  · filter_upwards [hc,ae_nonnegative m n,ae_total_nonnegative m n] with a h ha hB
    obtain ⟨s,hs,hn,hp⟩ := h
    intro S v hv
    exact dominated _ a _ ha (fill_nonnegative hB S hv) q _ hq hB
      (feasibleEvery F a s hs hn _ hp (S : Set (Fin n)) _) z d

theorem mixedBounds (F G : Family m n) (z : ℂ) (d : ℕ) {q : ℝ} (hq : 0 ≤ q)
    (hc : ordinaryCompetitor F q) (hc' : ordinaryCompetitor G q) :
    Bounds (mixedCubes F G z d) (max z.re 0*q) := by
  constructor
  · intro S
    exact jointMixed (fun r c => measurableBoardEntry r c) (jointFill (measurableTotal m n) S) _ _ z d
  · filter_upwards [hc,hc',ae_nonnegative m n,ae_total_nonnegative m n] with a h h' ha hB
    obtain ⟨s,hs,hn,hp⟩ := h
    obtain ⟨l,hl,hn',hp'⟩ := h'
    intro S v hv
    exact mixedBound _ _ a _ ha (fill_nonnegative hB S hv) q _ hq hB
      (feasibleEvery F a s hs hn _ hp (S : Set (Fin n)) _)
      (feasibleEvery G a l hl hn' _ hp' (S : Set (Fin n)) _) z d

theorem innerIntegrable {V : Vals m n} {t : ℝ} (h : Bounds V t) :
    ∀ᵐ a ∂boardLaw m n, ∀ S, IntegrableOn (fun v => V S (a,v)) (cube (↥S) (boardTotal a)) := by
  filter_upwards [h.bound] with a ha
  intro S
  let μ := (volume : Measure (S → ℝ)).restrict (cube (↥S) (boardTotal a))
  letI : IsFiniteMeasure μ := ⟨by
    change (volume.restrict (cube (↥S) (boardTotal a))) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩
  have hmeas := (h.meas S).comp (measurable_const.prodMk measurable_id :
    Measurable (fun v : S → ℝ => (a,v)))
  exact (integrable_const (μ:=μ) (Real.exp (t*boardTotal a))).mono' hmeas.aestronglyMeasurable
    ((ae_restrict_mem (μ:=volume) measurableSet_Icc).mono (fun v hv => ha S v hv))

theorem outerIntegrable {V : Vals m n} {t : ℝ} (h : Bounds V t) (ht : t<1) (S : Finset (Fin n)) :
    Integrable (term V S) (boardLaw m n) := by
  apply (tilted_abs_pow_integrable m n (Fintype.card S) ht).mono'
    (measurableCubeIntegral (measurableTotal m n) (V S) (h.meas S)).aestronglyMeasurable
  filter_upwards [h.bound,ae_total_nonnegative m n] with a ha hB
  simpa only [term,abs_of_nonneg hB,mul_comm] using cubeNorm hB (fun v : S → ℝ => V S (a,v)) (ha S)

theorem sumAverage {V : Vals m n} {t : ℝ} (h : Bounds V t) (ht : t<1) (d : ℕ) :
    (∫ a, cubeSum d V a ∂boardLaw m n) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d, avg V S := by
  unfold cubeSum avg
  exact integral_finsetSum _ (fun S _ => outerIntegrable h ht S)

end WastlundGhostColumnAveraging

#print axioms WastlundGhostColumnAveraging.innerIntegrable
#print axioms WastlundGhostColumnAveraging.sumAverage
