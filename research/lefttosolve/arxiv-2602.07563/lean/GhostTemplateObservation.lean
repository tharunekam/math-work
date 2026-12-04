import GhostObservedCap
import GhostTemplateWinner

noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace WastlundGhostTemplateObservation

open WastlundObservedMatching WastlundGhostClockChoice WastlundGhostObservedBoard
open WastlundGhostMatchingObservation WastlundGhostWeightedRace WastlundGhostBoardRace
open WastlundAdaptiveRace WastlundGhostObservedCap

variable {R C K J : Type*} [Fintype R] [Fintype C] [Fintype K] [Fintype J]
variable [DecidableEq R] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G] (r₀ : Outside U)
variable (r : K ↪ R ⊕ C) (hr : ∀ y, y ∈ range r → used U G y)
variable (B : Obs U G → ℝ)

abbrev Candidates (r : K ↪ R ⊕ C) := Template J (R ⊕ C) C (range r)

def summary (base : Candidates (J:=J) r) (o : Obs U G) : ℝ × C := by
  classical
  letI : Fintype (Candidates (J:=J) r) := Fintype.ofFinite _
  exact choose base (fun s => price s (data U G r₀ r hr B o)) newCol Finset.univ.toList

theorem measurableSummary (base : Candidates (J:=J) r) (hB : Measurable B) :
    Measurable (summary U G r₀ r hr B base) := by
  classical
  unfold summary
  apply measurableChoice
  intro s
  exact (measurablePrice s).comp (measurableData U G r₀ r hr B hB)

theorem attains (base : Candidates (J:=J) r) (o : Obs U G) :
    ∃ s : Candidates (J:=J) r,
      summary U G r₀ r hr B base o = (price s (data U G r₀ r hr B o),newCol s) ∧
      ∀ t : Candidates (J:=J) r, price s (data U G r₀ r hr B o) ≤ price t (data U G r₀ r hr B o) := by
  classical
  unfold summary
  letI : Fintype (Candidates (J:=J) r) := Fintype.ofFinite _
  let f (s : Candidates (J:=J) r) := price s (data U G r₀ r hr B o)
  let l := (Finset.univ : Finset (Candidates (J:=J) r)).toList
  obtain ⟨s,_,he⟩ := chooseAttains base f newCol l
  refine ⟨s,he,fun t => ?_⟩
  have ht : t ∈ base::l := List.mem_cons_of_mem _ (by simp [l])
  exact (congrArg Prod.fst he).symm.le.trans (chooseLeast base f newCol l t ht)

def select (b : Outside G) (base : Candidates (J:=J) r) (o : Obs U G) : Outside G :=
  let c := (summary U G r₀ r hr B base o).2
  if h : G c then b else ⟨c,h⟩

theorem measurableSelect (b : Outside G) (base : Candidates (J:=J) r) (hB : Measurable B) :
    Measurable (select U G r₀ r hr B b base) := by
  let clip (c : C) : Outside G := if h : G c then b else ⟨c,h⟩
  have hc : Measurable clip := measurable_of_countable _
  exact hc.comp (measurable_snd.comp (measurableSummary U G r₀ r hr B base hB))

/-- The estimated full price and the column of the unique new physical
edge are functions of exposed costs and surviving outside minima alone. -/
theorem optimalPair (base opt : Candidates (J:=J) r) (v : Board R C)
    (hr' : ∀ y, used U G y → y ∈ range r)
    (bound : ∀ c,out U G r₀ (info U G v) c ≤ B (info U G v))
    (σ : (R ⊕ C) → C → ℝ)
    (hσ : σ = WastlundGhostCloneCost.cost (fun a j => (v j).2 a) (fun j => (v j).1)
      univ (B (info U G v)))
    (ht : ∀ (r' : J ↪ R ⊕ C) (c : J ↪ C),
      (∑ i,σ (r' i) (c i))=(∑ i,σ (Rows opt i) (Cols opt i)) →
      support r' c=support (Rows opt) (Cols opt))
    (hopt : ∀ (r' : J ↪ R ⊕ C) (c : J ↪ C),
      (∑ i,σ (Rows opt i) (Cols opt i)) ≤ ∑ i,σ (r' i) (c i)) :
    (summary U G r₀ r hr B base (info U G v)).1=(∑ i,σ (Rows opt i) (Cols opt i)) ∧
    (outsideRow U G r₀ v (summary U G r₀ r hr B base (info U G v)).2,
      (summary U G r₀ r hr B base (info U G v)).2)=(Rows opt (newSlot opt),newCol opt) := by
  let pick := outsideRow U G r₀ v
  let o := info U G v
  have ho (c : C) : pick c ∉ range r := fun h => genuinelyOutside U G r₀ v c (hr _ h)
  have hm (c : C) (y : R ⊕ C) (hy : y ∉ range r) : σ (pick c) c ≤ σ y c := by
    rw [hσ]
    rw [show pick c=outsideRow U G r₀ v c from rfl,priceObserved]
    exact cheapest U G r₀ v _ bound c y (fun h => hy (hr' y h))
  have hdata : data U G r₀ r hr B o=((fun y c => σ y.val c),fun c=>σ (pick c) c) := by
    rw [hσ]
    exact actualData U G r₀ r hr B v
  obtain ⟨sel,he,hle⟩ := attains U G r₀ r hr B base o
  change (summary U G r₀ r hr B base o).1=_ ∧ (pick (summary U G r₀ r hr B base o).2,_)=_
  rw [he]
  have h := hle opt
  rw [hdata] at h ⊢
  exact ⟨(fillPrice sel σ pick ho).symm.trans (realizeOptimal opt sel σ pick ho hm hopt h),
    selectedEdge opt sel σ pick ho hm ht hopt h⟩

end WastlundGhostTemplateObservation
