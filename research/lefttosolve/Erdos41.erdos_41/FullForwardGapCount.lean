module
prelude
public import FullForwardGapLedger

@[expose] public section
namespace Erdos41.FullForwardGapCount

noncomputable def cumulative (A : Set Nat) (x : Nat) : Nat :=
  (UnfoldedGapBanach.positiveGaps A ∩ Set.Icc 1 x).ncard

/-- The genuine half-open window is the increment of the full positive-gap counting function. -/
theorem increment (A : Set Nat) (a R : Nat) :
    FullForwardGapLedger.window A a R = cumulative A (a+R) - cumulative A a := by
  classical
  let D := UnfoldedGapBanach.positiveGaps A
  let X := D ∩ Set.Icc 1 a
  let Y := D ∩ Set.Icc 1 (a+R)
  have sub : X ⊆ Y := by
    intro x hx
    exact ⟨hx.1,hx.2.1,by have := hx.2.2; omega⟩
  have diff : Y \ X = D ∩ Set.Ioc a (a+R) := by
    ext x
    constructor
    · rintro ⟨y,nx⟩
      change x∈D ∧ 1≤x ∧ x≤a+R at y
      have left : a<x := by
        by_contra! short
        exact nx ⟨y.1,y.2.1,short⟩
      exact ⟨y.1,left,y.2.2⟩
    · rintro ⟨site,lo,hi⟩
      exact ⟨⟨site,by omega,hi⟩,fun hx => (Nat.not_lt_of_ge hx.2.2) lo⟩
  change (D ∩ Set.Ioc a (a+R)).ncard=Y.ncard-X.ncard
  rw [←diff,Set.ncard_sdiff sub ((Set.finite_Icc 1 a).subset Set.inter_subset_right)]

/-- The full cumulative-count forward-incidence inequality has the same 2R budget for every
finite anchor family, with no location or cardinality restrictions. -/
theorem sum (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A)
    (T : Finset Nat) (old : ∀ a ∈ T,a∈A) (R : Nat) :
    (∑ a ∈ T, (cumulative A (a+R)-cumulative A a)) ≤ 2*R := by
  simpa only [increment] using FullForwardGapLedger.sum A B T old R

end Erdos41.FullForwardGapCount
#print axioms Erdos41.FullForwardGapCount.increment
#print axioms Erdos41.FullForwardGapCount.sum
