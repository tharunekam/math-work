import GhostSelectedMark
import GhostRaceRegularity
import GhostMixed

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace WastlundGhostFixedRace

open WastlundObservedMatching WastlundGhostPhysical WastlundGhostDeletion WastlundGhostSwitch
open WastlundGhostStatistic WastlundGhostEdge WastlundGhostTemplateObservation
open WastlundGhostObservedCap WastlundGhostClockChoice WastlundGhostBoardRace
open WastlundGhostWeightedRace WastlundAdaptiveRace WastlundGhostPhysicalSelector
open WastlundGhostSelectedMark WastlundGhostMatchingObservation WastlundGhostSmallObservation

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
variable [MeasurableSpace C] [MeasurableSingletonClass C]

def raw (p : Finset (Edge R C)) (F H : Set (Finset (Edge R C))) (z : ℂ) (v : Board R C) : ℂ :=
  if best F (fun r j => (v j).2 r) (fun j => (v j).1) p then
    WastlundGhostMixed.fullValue H (fun r j => (v j).2 r) (fun j => (v j).1) z else 0

def increment (p : Finset (Edge R C)) (F H : Set (Finset (Edge R C))) (z : ℂ)
    (v : Board R C) : ℂ :=
  if best F (fun r j => (v j).2 r) (fun j => (v j).1) p then
    recorded H (fun r j => (v j).2 r) (fun j => (v j).1) z ((ghostColumns p).card+1) else 0

variable (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G] (r₀ : Outside U)
variable (k : ℕ) (b : C) (p : Finset (Edge R C)) (hp : p ∈ small k univ b)
variable (hr : ∀ y, y ∈ range (rows p hp.1.1) ↔ used U G y)

def oldEvent : Set (WastlundGhostObservedBoard.Obs U G) :=
  {o | smallTest (rows p hp.1.1) (survivingCols k univ b p hp)
    (restrict b (data U G r₀ (rows p hp.1.1) (fun y => (hr y).mp)
      (cutoff U G r₀ p hp.1.1 hr) o))}

theorem oldMeasurable : MeasurableSet (oldEvent U G r₀ k b p hp hr) :=
  measurableOldEvent U G r₀ _ _ _ _ _ (measurableCutoff U G r₀ p hp.1.1 hr)

theorem oldIff (v : Board R C) (hw : ∀ r c,0 ≤ (v c).2 r) (hx : ∀ c,0 ≤ (v c).1) :
    info U G v ∈ oldEvent U G r₀ k b p hp hr ↔
      best (small k univ b) (fun r j => (v j).2 r) (fun j => (v j).1) p := by
  letI : Nonempty C := ⟨b⟩
  cases isEmpty_or_nonempty (↥p) with
  | inl he =>
    letI := he
    have hk : k=0 := (hp.1.2.1).symm.trans (by simpa only [← Fintype.card_coe] using Fintype.card_eq_zero)
    subst k
    refine ⟨fun _ => emptyOptimal b univ _ _ p hp,fun _ => ?_⟩
    intro _ _ j
    exact isEmptyElim j
  | inr he =>
    letI := he
    exact actualSmall U G r₀ k b p hp hr v hw hx

def factor (z : ℂ) (o : WastlundGhostObservedBoard.Obs U G) : ℂ :=
  (oldEvent U G r₀ k b p hp hr).indicator (fun h =>
    Complex.exp (z*((summary U G r₀ (rows p hp.1.1) (fun y => (hr y).mp)
      (cutoff U G r₀ p hp.1.1 hr) (initial U G r₀ k b p hp hr) h).1:ℂ))) o

theorem factorMeasurable (z : ℂ) : Measurable (factor U G r₀ k b p hp hr z) := by
  have h := measurable_fst.comp (measurableSummary U G r₀ (rows p hp.1.1) (fun y => (hr y).mp)
    (cutoff U G r₀ p hp.1.1 hr) (initial U G r₀ k b p hp hr) (measurableCutoff U G r₀ p hp.1.1 hr))
  exact (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp h))).indicator
    (oldMeasurable U G r₀ k b p hp hr)

def chosen :=
  select U G r₀ (rows p hp.1.1) (fun y => (hr y).mp) (cutoff U G r₀ p hp.1.1 hr)
    (⟨b,missing U G k b p hp hr⟩ : Outside G) (initial U G r₀ k b p hp hr)

theorem chosenMeasurable : Measurable (chosen U G r₀ k b p hp hr) :=
  measurableSelect U G r₀ _ _ _ _ _ (measurableCutoff U G r₀ p hp.1.1 hr)

def winSet : Set (Board R C) :=
  {v | wins (chosen U G r₀ k b p hp hr (info U G v)) (reveal U G v).2}

theorem winMeasurable : MeasurableSet (winSet U G r₀ k b p hp hr) := by
  let J := chosen U G r₀ k b p hp hr
  have hj : Measurable (fun v => J (info U G v)) :=
    (chosenMeasurable U G r₀ k b p hp hr).comp (measurableInfo U G)
  have he : winSet U G r₀ k b p hp hr =
      ⋃ c : Outside G, {v | J (info U G v)=c} ∩ {v | wins c (reveal U G v).2} := by
    ext v
    simp [winSet,J]
  rw [he]
  exact MeasurableSet.iUnion fun c =>
    ((hj (measurableSet_singleton c)).inter ((measurableWin c).preimage
      (measurable_snd.comp (splitBoard U G (1:ℝ) zero_lt_one).measurable)))

theorem representation (a : ℝ) (ha : 0 < a) (z : ℂ) (large : (family (k+1) (univ : Set C) :
    Set (Finset (Edge R C))).Nonempty) :
    ∀ᵐ v ∂boardLaw C a (fun _ : R => 1),
      raw p (small k univ b) (family (k+1) univ) z v = factor U G r₀ k b p hp hr z (info U G v) ∧
      increment p (small k univ b) (family (k+1) univ) z v =
        (winSet U G r₀ k b p hp hr).indicator
          (fun v => factor U G r₀ k b p hp hr z (info U G v)) v := by
  filter_upwards [WastlundGhostRaceRegularity.regular (R:=R) (C:=C) a ha] with v hv
  obtain ⟨hx,hw,ties,uniq⟩ := hv
  have ih := oldIff U G r₀ k b p hp hr v hw hx
  by_cases h : best (small k univ b) (fun r j => (v j).2 r) (fun j => (v j).1) p
  · obtain ⟨q,hq⟩ := uniq (small k univ b) ⟨p,hp⟩
    have hs : uniqueBest (small k univ b) (fun r j => (v j).2 r) (fun j => (v j).1) p := by
      rw [hq.2 p h]
      exact hq
    obtain ⟨s,ht⟩ := uniq (family (k+1) univ) large
    have pe := (WastlundGhostPhysicalSelector.physical U G r₀ k b p hp hr v hw hx hs s ht).1
    have ca := changeCount U G r₀ k b p hp hr v hw hx (fun c i => ties c i.val) hs s ht
    have hf : factor U G r₀ k b p hp hr z (info U G v)=Complex.exp
        (z*(amount (fun r j => (v j).2 r) (fun j => (v j).1) s:ℂ)) := by
      unfold factor
      rw [Set.indicator_of_mem (ih.mpr h),pe]
    constructor
    · rw [raw,if_pos h,WastlundGhostMixed.fullWinner _ _ _ z s ht,hf]
    · unfold increment
      rw [if_pos h]
      by_cases win : v ∈ winSet U G r₀ k b p hp hr
      · rw [Set.indicator_of_mem win,hf]
        exact onWinner z ht (by simpa only [if_pos (show wins _ _ from win)] using ca)
      · rw [Set.indicator_of_notMem win]
        apply absent
        rintro ⟨t,hT,hd⟩
        have cc : (ghostColumns s).card=(ghostColumns p).card := by
          simpa only [if_neg (show ¬wins _ _ from win),Nat.add_zero] using ca
        rw [uniqueEq hT ht,cc] at hd
        omega
  · have hn := fun hm => h (ih.mp hm)
    have hz : factor U G r₀ k b p hp hr z (info U G v)=0 := Set.indicator_of_notMem hn _
    constructor
    · simp [raw,h,hz]
    · by_cases win : v ∈ winSet U G r₀ k b p hp hr <;> simp [increment,h,Set.indicator,win,hz]

/-- Positive-rate ghost selection on the actual physical board, conditional
on a proposed small support p. No abstract independence or nesting premise
remains. -/
theorem race (a : ℝ) (ha : 0 < a) (z : ℂ) (large : (family (k+1) (univ : Set C) :
    Set (Finset (Edge R C))).Nonempty) :
    (∫ v, increment p (small k univ b) (family (k+1) univ) z v ∂boardLaw C a (fun _ : R => 1)) =
      (a/(a+Fintype.card (Outside U))) •
      ∫ v, raw p (small k univ b) (family (k+1) univ) z v ∂boardLaw C a (fun _ : R => 1) := by
  have hrp := representation U G r₀ k b p hp hr a ha z large
  have eq := integral_congr_ae (hrp.mono (fun _ h => h.2))
  rw [eq,integral_indicator (winMeasurable U G r₀ k b p hp hr)]
  rw [weighted U G a ha _ (chosenMeasurable U G r₀ k b p hp hr) _
    (factorMeasurable U G r₀ k b p hp hr z)]
  rw [integral_congr_ae (hrp.mono (fun _ h => h.1))]

end WastlundGhostFixedRace
