import GhostClockChoice
import GhostOutsideEdge

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace WastlundGhostPhysicalRaceFraction
open WastlundGhostPhysical WastlundGhostDeletion WastlundGhostSwitch WastlundGhostStatistic
open WastlundGhostEdge WastlundGhostOutsideEdge WastlundGhostClockChoice WastlundGhostRowCounts
open WastlundGhostBoardRace WastlundAdaptiveRace

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
variable [MeasurableSpace C] [MeasurableSingletonClass C]

abbrev occupied (p : Finset (Edge R C)) (hp : Legal p) (r : R) : Prop :=
  Sum.inl r ∈ range (rows p hp)

abbrev ghostUsed (p : Finset (Edge R C)) (hp : Legal p) (c : C) : Prop :=
  Sum.inr c ∈ range (rows p hp)

theorem rangeUsed (p : Finset (Edge R C)) (hp : Legal p) (y : R ⊕ C) :
    y ∈ range (rows p hp) ↔ used (occupied p hp) (ghostUsed p hp) y := by
  cases y <;> rfl

theorem clockCount (p : Finset (Edge R C)) (hp : Legal p) (hfit : p.card ≤ Fintype.card R) :
    Fintype.card (Outside (occupied p hp)) = Fintype.card R-p.card+(ghostColumns p).card := by
  classical
  let E : Subtype (ghostUsed p hp) ≃ (↥(ghostColumns p)) :=
    { toFun := fun c => ⟨c.val,by
        have h := (cloneUsed p hp c.val).mp c.property
        simpa [ghostColumns] using h⟩
      invFun := fun c => ⟨c.val,(cloneUsed p hp c.val).mpr (by
        have h := c.property
        simpa [ghostColumns] using h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have e := Fintype.card_congr E
  rw [Fintype.card_coe] at e
  have h := outsideCount (rows p hp) (by simpa only [Fintype.card_coe] using hfit)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_coe] at h
  exact h.trans (congrArg (fun j => Fintype.card R-p.card+j) e)

end WastlundGhostPhysicalRaceFraction
