import GhostPhysicalSelector

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace WastlundGhostSelectedMark

open WastlundObservedMatching WastlundGhostPhysical WastlundGhostDeletion WastlundGhostSwitch
open WastlundGhostStatistic WastlundGhostEdge WastlundGhostRowCounts WastlundGhostTemplateObservation
open WastlundGhostObservedCap WastlundGhostPhysicalNesting WastlundGhostOutsideEdge
open WastlundGhostClockChoice WastlundGhostBoardRace WastlundGhostWeightedRace WastlundAdaptiveRace
open WastlundGhostPhysicalSelector

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
variable [MeasurableSpace C] [MeasurableSingletonClass C]
variable (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G] (r₀ : Outside U)

theorem calledGhost (v : Board R C) (c : C) (good : ¬G c) (ht : ∀ i : Outside U,(v c).1 ≠ (v c).2 i.val) :
    outsideRow U G r₀ v c = Sum.inr c ↔ wins (⟨c,good⟩ : Outside G) (reveal U G v).2 := by
  unfold outsideRow
  rw [if_neg good]
  let q := ((v c).1,fun i : Outside U => (v c).2 i.val)
  change (label q).elim (Sum.inr c) (fun i => Sum.inl i.val) = _ ↔ ∀ i : Outside U,q.1 < q.2 i
  rw [← ghostIff q ht]
  cases label q <;> simp

theorem markedRow (e : Edge R C) : rowId e = Sum.inr e.2 ↔ e.1 = none := by
  rcases e with ⟨o,c⟩
  cases o <;> simp [rowId]

theorem missing (k : ℕ) (b : C) (p : Finset (Edge R C)) (hp : p ∈ small k univ b)
    (hr : ∀ y, y ∈ range (rows p hp.1.1) ↔ used U G y) : ¬G b := by
  intro hb
  have he := (cloneUsed p hp.1.1 b).mp ((hr (Sum.inr b)).mpr hb)
  exact hp.2 (none,b) he rfl

/-- Conditional on a fixed smaller winner, the increase of the number of
ghost columns is exactly the unseen race label of the selected column. -/
theorem changeCount (k : ℕ) (b : C) (p : Finset (Edge R C)) (hp : p ∈ small k univ b)
    (hr : ∀ y, y ∈ range (rows p hp.1.1) ↔ used U G y) (v : Board R C)
    (hw : ∀ r c,0 ≤ (v c).2 r) (hx : ∀ c,0 ≤ (v c).1)
    (ties : ∀ c (r : Outside U),(v c).1 ≠ (v c).2 r.val)
    (hsmall : uniqueBest (small k univ b) (fun r j => (v j).2 r) (fun j => (v j).1) p)
    (s : Finset (Edge R C)) (hfull : uniqueBest (family (k+1) univ)
      (fun r j => (v j).2 r) (fun j => (v j).1) s) :
    let B := cutoff U G r₀ p hp.1.1 hr
    let chosen := select U G r₀ (rows p hp.1.1) (fun y => (hr y).mp) B
      (⟨b,missing U G k b p hp hr⟩ : Outside G) (initial U G r₀ k b p hp hr) (info U G v)
    (ghostColumns s).card = (ghostColumns p).card +
      if wins chosen (reveal U G v).2 then 1 else 0 := by
  classical
  let B := cutoff U G r₀ p hp.1.1 hr
  let o := info U G v
  let r := rows p hp.1.1
  let t := initial U G r₀ k b p hp hr
  let result := summary U G r₀ r (fun y => (hr y).mp) B t o
  let fallback : Outside G := ⟨b,missing U G k b p hp hr⟩
  let j := select U G r₀ r (fun y => (hr y).mp) B fallback t o
  have hcap := WastlundGhostObservedBoard.capProperties (oldPrice U G p hp.1.1 hr o)
    (WastlundGhostObservedBoard.out U G r₀ o)
  have nest := physicalNested k univ b _ _ (B o) (hcap b).1 hw hx p s hsmall hfull.1
    (fullBound U G r₀ k b p s hp hr v hfull.1)
  have card : s.card=p.card+1 := by rw [hfull.1.1.2.1,hp.1.2.1]
  obtain ⟨_,e,he,ec,er⟩ := WastlundGhostPhysicalSelector.physical U G r₀ k b p hp hr v hw hx hsmall s hfull
  change result.2 = e.val.2 at ec
  change outsideRow U G r₀ v result.2 = rowId e.val at er
  have hg : ¬G result.2 := by
    intro h
    rw [ec] at h
    have old := (cloneUsed p hp.1.1 e.val.2).mp ((hr _).mpr h)
    exact outsideColumn p s hp.1.1 hfull.1.1.1 nest e he old
  have hj : j.val=result.2 := by change (if h : G result.2 then fallback else ⟨result.2,h⟩).val=_; rw [dif_neg hg]
  have win : wins j (reveal U G v).2 ↔ e.val.1=none := by
    have e' : j=⟨result.2,hg⟩ := Subtype.ext hj
    rw [e',← calledGhost U G r₀ v result.2 hg (ties _),er,ec]
    exact markedRow e.val
  obtain ⟨a,ha,_,ct⟩ := ghostChange p s hp.1.1 hfull.1.1.1 card nest
  obtain ⟨f,_,uniq⟩ := oneNew (by simpa using card) (rows p hp.1.1) (rows s hfull.1.1.1) nest
  have ae : a=e := (uniq a ha).trans (uniq e he).symm
  change (ghostColumns s).card = (ghostColumns p).card + if wins j (reveal U G v).2 then 1 else 0
  simpa only [ae,win] using ct

end WastlundGhostSelectedMark
