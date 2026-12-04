import GhostClockChoice
import ObservedMatching

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace WastlundGhostMatchingObservation

open WastlundGhostClockChoice WastlundGhostObservedBoard WastlundGhostWeightedRace
open WastlundGhostBoardRace WastlundAdaptiveRace WastlundObservedMatching

variable {R C K : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
variable (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G]

/-- The price of a previously used augmented row is exposed in every column.
A ghost clone can only serve its own column. -/
def known (B : Obs U G → ℝ) (s : {r : R ⊕ C // used U G r}) (c : C) (o : Obs U G) : ℝ :=
  match s with
  | ⟨.inl r,h⟩ => ord U G o ⟨r,h⟩ c
  | ⟨.inr d,h⟩ => if d=c then gho U G o ⟨d,h⟩ else B o+1

theorem measurableKnown (B : Obs U G → ℝ) (hB : Measurable B)
    (s : {r : R ⊕ C // used U G r}) (c : C) : Measurable (known U G B s c) := by
  rcases s with ⟨r | j,h⟩
  · exact measOrd U G ⟨r,h⟩ c
  · change Measurable (fun o => if j=c then gho U G o ⟨j,h⟩ else B o+1)
    by_cases e : j=c
    · simpa only [if_pos e] using measGho U G ⟨j,h⟩
    · simpa only [if_neg e] using (hB.add (measurable_const (a:=(1:ℝ))))

theorem actualKnown (B : Obs U G → ℝ) (s : {r : R ⊕ C // used U G r}) (c : C)
    (v : Board R C) :
    known U G B s c (info U G v)=WastlundGhostCloneCost.cost
      (fun r j => (v j).2 r) (fun j => (v j).1) univ (B (info U G v)) s.val c := by
  rcases s with ⟨r | j,h⟩
  · rw [ordinaryCost]; exact observeOrd U G v ⟨r,h⟩ c
  · rw [cloneCost]
    by_cases e : j=c
    · subst c
      exact (if_pos rfl).trans ((observeGho U G v ⟨j,h⟩).trans (if_pos rfl).symm)
    · simp only [known,if_neg e]

variable (r₀ : Outside U)

/-- Assemble the observations for a fixed old support. All padding costs
are determined by the same observed data as the old matching price. -/
def data (r : K ↪ R ⊕ C) (hr : ∀ y, y ∈ range r → used U G y) (B : Obs U G → ℝ)
    (o : Obs U G) : Information (range r) C :=
  (fun a c => known U G B ⟨a.val,hr a.val a.property⟩ c o, out U G r₀ o)

theorem measurableData (r : K ↪ R ⊕ C) (hr : ∀ y, y ∈ range r → used U G y)
    (B : Obs U G → ℝ) (hB : Measurable B) : Measurable (data U G r₀ r hr B) := by
  apply Measurable.prodMk
  · apply measurable_pi_lambda
    intro y
    apply measurable_pi_lambda
    intro c
    exact measurableKnown U G B hB _ c
  · apply measurable_pi_lambda
    intro c
    exact measOut U G r₀ c

theorem actualData (r : K ↪ R ⊕ C) (hr : ∀ y, y ∈ range r → used U G y)
    (B : Obs U G → ℝ) (v : Board R C) :
    data U G r₀ r hr B (info U G v) =
    ((fun a c => WastlundGhostCloneCost.cost (fun r j => (v j).2 r) (fun j => (v j).1)
      univ (B (info U G v)) a.val c), fun c =>
      WastlundGhostCloneCost.cost (fun r j => (v j).2 r) (fun j => (v j).1)
      univ (B (info U G v)) (outsideRow U G r₀ v c) c) := by
  apply Prod.ext
  · funext a c
    exact actualKnown U G B _ c v
  · funext c
    exact (priceObserved U G r₀ v _ c).symm

/-- Restrict reported costs to the board with the distinguished column removed. -/
def restrict {A : Set (R ⊕ C)} (b : C) (v : Information A C) : Information A {c : C // c ≠ b} :=
  (fun a c => v.1 a c.val,fun c => v.2 c.val)

theorem measurableRestrict {A : Set (R ⊕ C)} (b : C) :
    Measurable (restrict (A:=A) b) := by
  apply Measurable.prodMk
  · apply measurable_pi_lambda; intro y
    apply measurable_pi_lambda; intro c
    exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)
  · apply measurable_pi_lambda; intro c
    exact (measurable_pi_apply _).comp measurable_snd

/-- Testing one old matching for optimality is measurable using only the
revealed rows, revealed ghost columns and outside minima. -/
theorem measurableOldEvent [Fintype K] (r : K ↪ R ⊕ C)
    (hr : ∀ y, y ∈ range r → used U G y) (b : C) (c : K ↪ {j : C // j ≠ b})
    (B : Obs U G → ℝ) (hB : Measurable B) :
    MeasurableSet {o : Obs U G | smallTest r c (restrict b (data U G r₀ r hr B o))} :=
  (measurableSmallTest r c).preimage ((measurableRestrict b).comp (measurableData U G r₀ r hr B hB))

/-- The reported optimum test recovers ordinary optimality on the cloned
board at its observed finite cutoff, even when a potential new row is a ghost. -/
theorem actualOldEvent [Fintype K] [Nonempty K] (r : K ↪ R ⊕ C)
    (hr : ∀ y, y ∈ range r ↔ used U G y) (b : C) (c : K ↪ {j : C // j ≠ b})
    (B : Obs U G → ℝ) (v : Board R C) (bound : ∀ j,out U G r₀ (info U G v) j ≤ B (info U G v)) :
    smallTest r c (restrict b (data U G r₀ r (fun y => (hr y).mp) B (info U G v))) ↔
      ∀ (r' : K ↪ R ⊕ C) (c' : K ↪ {j : C // j ≠ b}),
      (∑ i, WastlundGhostCloneCost.cost (fun a j => (v j).2 a) (fun j => (v j).1)
        univ (B (info U G v)) (r i) (c i).val) ≤
      ∑ i, WastlundGhostCloneCost.cost (fun a j => (v j).2 a) (fun j => (v j).1)
        univ (B (info U G v)) (r' i) (c' i).val := by
  rw [actualData]
  apply smallOptimality r c
    (fun y (j : {z : C // z ≠ b}) => WastlundGhostCloneCost.cost
      (fun a d => (v d).2 a) (fun d => (v d).1) univ (B (info U G v)) y j.val)
    (fun j : {z : C // z ≠ b} => outsideRow U G r₀ v j.val)
  · intro j h
    exact genuinelyOutside U G r₀ v j.val ((hr _).mp h)
  · intro j y hy
    rw [priceObserved]
    exact cheapest U G r₀ v _ bound j.val y (fun h => hy ((hr y).mpr h))

end WastlundGhostMatchingObservation
