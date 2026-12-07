module
prelude
public import UnfoldedGapDictionary
public import CofinalZeroRatio

@[expose] public section
namespace Erdos41.GapDictionaryZero
open Set Filter PositiveGapWord UnfoldedGapDictionary

/-- Subcritical simultaneous dictionary and error budgets at cofinal physical
prefixes imply the original real zero liminf. -/
theorem zero (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A)
    (small : ∀p n : Nat,0<p → ∃L h : Nat,n≤L ∧ p*(4*h+1)^3<L ∧
      ∃shifts : List Int,∃exceptions : List Edge,
        shifts.length≤h ∧ exceptions.length≤h^2 ∧ Explains A L shifts exceptions) :
    atTop.liminf (fun L : Nat => (A∩Icc 1 L).ncard/(L:ℝ)^(1/3:ℝ))=0 := by
  apply CofinalZeroRatio.zero
  intro p hp n
  obtain ⟨L,h,hi,b,shifts,exceptions,k,q,cover⟩ := small p n hp
  have rank := finite A B L h shifts exceptions k q cover
  exact ⟨L,hi,Nat.lt_of_le_of_lt (Nat.mul_le_mul_left p (Nat.pow_le_pow_left rank 3)) b⟩

end Erdos41.GapDictionaryZero
#print axioms Erdos41.GapDictionaryZero.zero
