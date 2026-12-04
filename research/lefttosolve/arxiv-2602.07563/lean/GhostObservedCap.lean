import GhostSmallObservation
import GhostOutsideEdge

noncomputable section
open Set MeasureTheory
open scoped BigOperators

namespace WastlundGhostObservedCap

open WastlundGhostClockChoice WastlundGhostObservedBoard WastlundGhostWeightedRace WastlundGhostBoardRace
open WastlundAdaptiveRace WastlundGhostPhysical WastlundGhostDecodedRows WastlundGhostCloneCost
open WastlundGhostDeletion WastlundGhostSwitch WastlundGhostStatistic WastlundGhostEdge
open WastlundGhostMatchingObservation WastlundGhostOutsideEdge WastlundGhostSmallObservation
open WastlundObservedMatching

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
variable (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G] (r₀ : Outside U)

def oldPrice (p : Finset (Edge R C)) (lp : Legal p)
    (hr : ∀ y, y ∈ range (rows p lp) ↔ used U G y) (o : Obs U G) : ℝ :=
  ∑ i : p, known U G (fun _ => 0) ⟨rows p lp i,(hr _).mp ⟨i,rfl⟩⟩ (cols p lp i) o

theorem measurableOldPrice (p : Finset (Edge R C)) (lp : Legal p)
    (hr : ∀ y, y ∈ range (rows p lp) ↔ used U G y) : Measurable (oldPrice U G p lp hr) := by
  apply Finset.measurable_sum
  intro i _
  exact measurableKnown U G _ measurable_const _ _

theorem oldPrice_eq (p : Finset (Edge R C)) (lp : Legal p)
    (hr : ∀ y, y ∈ range (rows p lp) ↔ used U G y) (v : Board R C) :
    oldPrice U G p lp hr (info U G v)=amount (fun r j => (v j).2 r) (fun j => (v j).1) p := by
  unfold oldPrice
  calc
    _ = ∑ i : p, cost (fun r j => (v j).2 r) (fun j => (v j).1) univ 0
      (rows p lp i) (cols p lp i) := by
        apply Finset.sum_congr rfl
        intro i _
        exact actualKnown U G (fun _ => 0) _ _ v
    _ = _ := scoreRows p lp univ (fun _ _ => mem_univ _) _ _ _

def cutoff (p : Finset (Edge R C)) (lp : Legal p)
    (hr : ∀ y, y ∈ range (rows p lp) ↔ used U G y) (o : Obs U G) : ℝ :=
  cap (oldPrice U G p lp hr o) (out U G r₀ o)

theorem measurableCutoff (p : Finset (Edge R C)) (lp : Legal p)
    (hr : ∀ y, y ∈ range (rows p lp) ↔ used U G y) : Measurable (cutoff U G r₀ p lp hr) := by
  unfold cutoff cap
  apply Measurable.add _ measurable_const
  apply Measurable.add (measurableOldPrice U G p lp hr).abs
  apply Finset.measurable_sum
  intro c _
  exact (measOut U G r₀ c).abs

theorem cutoff_old (p : Finset (Edge R C)) (lp : Legal p)
    (hr : ∀ y, y ∈ range (rows p lp) ↔ used U G y) (v : Board R C) :
    amount (fun r j => (v j).2 r) (fun j => (v j).1) p ≤ cutoff U G r₀ p lp hr (info U G v) := by
  rw [← oldPrice_eq U G p lp hr v]
  unfold cutoff cap
  linarith [le_abs_self (oldPrice U G p lp hr (info U G v)),
    Finset.sum_nonneg (s:=(Finset.univ : Finset C)) (fun j _ => abs_nonneg (out U G r₀ (info U G v) j))]

/-- An attained outside clock yields a legal physical edge at the observed
column. Ghost-clone indices stay attached to their own column. -/
theorem outsideRespects (v : Board R C) (c d : C) (h : outsideRow U G r₀ v c=Sum.inr d) : d=c := by
  unfold outsideRow at h
  by_cases g : G c
  · rw [if_pos g] at h
    cases e : label ((v c).2 r₀.val,fun r : Outside U => (v c).2 r.val) with
    | none => simp only [e,Option.elim_none] at h; cases h
    | some r => simp only [e,Option.elim_some] at h; cases h
  · rw [if_neg g] at h
    cases e : label ((v c).1,fun r : Outside U => (v c).2 r.val) with
    | none =>
      simp only [e,Option.elim_none] at h
      exact (Sum.inr.inj h).symm
    | some r => simp only [e,Option.elim_some] at h; cases h

theorem fullBound (k : ℕ) (b : C) (p s : Finset (Edge R C))
    (hp : p ∈ small k univ b) (hr : ∀ y, y ∈ range (rows p hp.1.1) ↔ used U G y)
    (v : Board R C) (hs : best (family (k+1) univ)
      (fun r j => (v j).2 r) (fun j => (v j).1) s) :
    amount (fun r j => (v j).2 r) (fun j => (v j).1) s ≤ cutoff U G r₀ p hp.1.1 hr (info U G v) := by
  let y := outsideRow U G r₀ v b
  let a := physical y b
  have ha : allowed (univ : Set C) y b := fun j h => ⟨outsideRespects U G r₀ v b j h,mem_univ _⟩
  have hi : rowId a=y := by
    cases ey : y with
    | inl r => simp [a,ey,physical,rowId]
    | inr d =>
      have h := (ha d ey).1
      simp [a,ey,physical,rowId,h]
  have ho : rowId a ∉ range (rows p hp.1.1) := by
    rw [hi]
    exact fun h => genuinelyOutside U G r₀ v b ((hr y).mp h)
  have hc := observedCutoff k b p s hp a rfl ho _ _ hs
  have hprice : a.1.elim (v b).1 (fun r => (v b).2 r) = out U G r₀ (info U G v) b := by
    have h := priceObserved U G r₀ v (0:ℝ) b
    change cost _ _ _ _ y b = _ at h
    simpa [cost,ha,a] using h
  rw [hprice,← oldPrice_eq U G p hp.1.1 hr v] at hc
  exact hc.trans (capProperties _ _ b).2.2

theorem actualSmall [Nonempty C] (k : ℕ) (b : C) (p : Finset (Edge R C)) [Nonempty (↥p)]
    (hp : p ∈ small k univ b) (hr : ∀ y, y ∈ range (rows p hp.1.1) ↔ used U G y)
    (v : Board R C) (hw : ∀ r c,0 ≤ (v c).2 r) (hx : ∀ c,0 ≤ (v c).1) :
    smallTest (rows p hp.1.1) (survivingCols k univ b p hp)
      (restrict b (data U G r₀ (rows p hp.1.1) (fun y => (hr y).mp)
        (cutoff U G r₀ p hp.1.1 hr) (info U G v))) ↔
      best (small k univ b) (fun r j => (v j).2 r) (fun j => (v j).1) p := by
  have hb := capProperties (oldPrice U G p hp.1.1 hr (info U G v)) (out U G r₀ (info U G v))
  rw [actualOldEvent U G r₀ _ hr _ _ _ _ (fun j => (hb j).2.1.le)]
  exact (cloneIff k univ b p hp _ _ _ (hb b).1 hw hx (cutoff_old U G r₀ p hp.1.1 hr v)).symm

end WastlundGhostObservedCap
