import GhostFixedRace

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace WastlundGhostPhysicalRaceFraction
open WastlundGhostPhysical WastlundGhostDeletion WastlundGhostSwitch WastlundGhostStatistic
open WastlundGhostEdge WastlundGhostOutsideEdge WastlundGhostClockChoice WastlundGhostRowCounts
open WastlundGhostBoardRace WastlundGhostFixedRace WastlundAdaptiveRace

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

/-- The exact positive-rate marked physical contribution for an arbitrary
feasible old support. Its rate fraction depends only on the old ghost count. -/
theorem actual (k : ℕ) (b : C) (p : Finset (Edge R C)) (hp : p ∈ small k univ b)
    (hfit : k < Fintype.card R) (a : ℝ) (ha : 0 < a) (z : ℂ)
    (large : (family (k+1) (univ : Set C) : Set (Finset (Edge R C))).Nonempty) :
    (∫ v, increment p (small k univ b) (family (k+1) univ) z v ∂boardLaw C a (fun _ : R => 1)) =
      (a/(a+((Fintype.card R-k+(ghostColumns p).card:ℕ):ℝ))) •
      ∫ v, raw p (small k univ b) (family (k+1) univ) z v ∂boardLaw C a (fun _ : R => 1) := by
  classical
  have hc := clockCount p hp.1.1 (hp.1.2.1.le.trans hfit.le)
  rw [hp.1.2.1] at hc
  have pos : 0 < Fintype.card (Outside (occupied p hp.1.1)) := by omega
  let r₀ := Classical.choice (Fintype.card_pos_iff.mp pos)
  have he := race (occupied p hp.1.1) (ghostUsed p hp.1.1) r₀ k b p hp
    (rangeUsed p hp.1.1) a ha z large
  rw [hc] at he
  exact he

end WastlundGhostPhysicalRaceFraction
