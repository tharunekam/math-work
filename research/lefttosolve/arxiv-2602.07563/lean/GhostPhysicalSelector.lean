import GhostTemplateObservation
import GhostObservedCap

noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace WastlundGhostPhysicalSelector

open WastlundObservedMatching WastlundGhostPhysical WastlundGhostDecodedRows
open WastlundGhostCloneCost WastlundGhostDeletion WastlundGhostSwitch WastlundGhostStatistic WastlundGhostEdge
open WastlundGhostRowCounts WastlundGhostTemplateWinner WastlundGhostTemplateObservation
open WastlundGhostPrivateRow WastlundGhostObservedCap WastlundGhostPhysicalNesting
open WastlundGhostClockChoice WastlundGhostBoardRace WastlundGhostWeightedRace WastlundAdaptiveRace

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
variable [MeasurableSpace C] [MeasurableSingletonClass C]
variable (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G] (r₀ : Outside U)
variable (k : ℕ) (b : C) (p : Finset (Edge R C)) (hp : p ∈ small k univ b)
variable (hr : ∀ y, y ∈ range (rows p hp.1.1) ↔ used U G y)

def initial : Candidates (J:=Option (↥p)) (rows p hp.1.1) := by
  let old := rows p hp.1.1
  let outside : R ⊕ C := Sum.inl r₀.val
  have ho : outside ∉ range old := fun h => r₀.property ((hr outside).mp h)
  let r : Option (↥p) ↪ (R ⊕ C) :=
    { toFun := fun i => i.elim outside old
      inj' := by
        rintro (_|i) (_|j) h
        · rfl
        · exact (ho ⟨j,h.symm⟩).elim
        · exact (ho ⟨i,h⟩).elim
        · exact congrArg some (old.injective h) }
  let c := extendCols (cols p hp.1.1) b (fun i => hp.2 i.val i.property)
  refine ⟨(r,c,none), ho,?_⟩
  rintro (_|i) h
  · exact (h rfl).elim
  · exact ⟨i,rfl⟩

/-- Fixed a smaller optimizer, the exposed statistic and selected outside
column recover the full optimum price and the actual added physical edge.
The column and its ghost winner can therefore enter the independence law. -/
theorem physical (v : Board R C) (hw : ∀ r c,0 ≤ (v c).2 r) (hx : ∀ c,0 ≤ (v c).1)
    (hsmall : uniqueBest (small k univ b) (fun r j => (v j).2 r) (fun j => (v j).1) p)
    (s : Finset (Edge R C)) (hfull : uniqueBest (family (k+1) univ)
      (fun r j => (v j).2 r) (fun j => (v j).1) s) :
    let B := cutoff U G r₀ p hp.1.1 hr
    let result := summary U G r₀ (rows p hp.1.1) (fun y => (hr y).mp) B
      (initial U G r₀ k b p hp hr) (info U G v)
    result.1=amount (fun r j => (v j).2 r) (fun j => (v j).1) s ∧
    ∃ e : s, rows s hfull.1.1.1 e ∉ range (rows p hp.1.1) ∧
      result.2 = e.val.2 ∧ outsideRow U G r₀ v result.2 = rowId e.val := by
  classical
  let J := Option (↥p)
  let old := rows p hp.1.1
  let B := cutoff U G r₀ p hp.1.1 hr
  let o := info U G v
  let w (r : R) (c : C) := (v c).2 r
  let x (c : C) := (v c).1
  let σ := cost w x univ (B o)
  have hsB := fullBound U G r₀ k b p s hp hr v hfull.1
  have hcap := WastlundGhostObservedBoard.capProperties (oldPrice U G p hp.1.1 hr o)
    (WastlundGhostObservedBoard.out U G r₀ o)
  have nest := physicalNested k univ b w x (B o) (hcap b).1 hw hx p s hsmall hfull.1 hsB
  have cardJ : Fintype.card J=k+1 := by simp [J,hp.1.2.1]
  let E : J ≃ (↥s) := Fintype.equivOfCardEq (by rw [cardJ,Fintype.card_coe,hfull.1.1.2.1])
  let nrow := E.toEmbedding.trans (rows s hfull.1.1.1)
  let ncol := E.toEmbedding.trans (cols s hfull.1.1.1)
  have ne : range old ⊆ range nrow := by
    rintro y hy
    obtain ⟨j,hj⟩ := nest hy
    exact ⟨E.symm j,by simpa [nrow] using hj⟩
  obtain ⟨t,htR,htC⟩ := nestedTemplate (by simp [J]) old nrow ncol ne
  have sc : (∑ i,σ (Rows t i) (Cols t i))=amount w x s := by
    rw [htR,htC]
    exact enumeratedScore s hfull.1.1.1 univ hfull.1.1.2.2 E w x (B o)
  have ho (r : J ↪ R ⊕ C) (c : J ↪ C) :
      (∑ i,σ (Rows t i) (Cols t i)) ≤ ∑ i,σ (r i) (c i) :=
    sc.le.trans (fullCertificate (k+1) univ r c cardJ w x (B o) (hcap b).1 hw hx s hfull.1 hsB)
  have hu (r : J ↪ R ⊕ C) (c : J ↪ C)
      (he : (∑ i,σ (r i) (c i))=∑ i,σ (Rows t i) (Cols t i)) :
      support r c=support (Rows t) (Cols t) :=
    (fullUnique (k+1) univ r c cardJ w x (B o) (hcap b).1 hw hx s hfull hsB (he.trans sc)).trans
      (fullUnique (k+1) univ (Rows t) (Cols t) cardJ w x (B o) (hcap b).1 hw hx s hfull hsB sc).symm
  obtain ⟨price,edge⟩ := optimalPair U G r₀ old (fun y => (hr y).mp) B
    (initial U G r₀ k b p hp hr) t v (fun y => (hr y).mpr)
    (fun c => (hcap c).2.1.le) σ rfl hu ho
  refine ⟨price.trans sc,E (newSlot t),?_,?_,?_⟩
  · have ho := t.property.1
    change Rows t (newSlot t) ∉ range old at ho
    rwa [htR] at ho
  · have hc := congrArg Prod.snd edge
    change _ = Cols t (newSlot t) at hc
    rwa [htC] at hc
  · have hr' := congrArg Prod.fst edge
    change _ = Rows t (newSlot t) at hr'
    rwa [htR] at hr'

end WastlundGhostPhysicalSelector
