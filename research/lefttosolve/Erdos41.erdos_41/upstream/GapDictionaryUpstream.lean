module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import GapDictionaryZero

@[expose] public section
namespace Erdos41.GapDictionaryUpstream
open Set Filter PositiveGapWord

theorem finite (A : Set Nat) (B : NtupleCondition A 3)
    (L h : Nat) (shifts : List Int) (errors : List Edge)
    (k : shifts.length≤h) (q : errors.length≤h^2)
    (cover : UnfoldedGapDictionary.Explains A L shifts errors) :
    (A∩Icc 1 L).ncard≤4*h+1 :=
  UnfoldedGapDictionary.finite A B L h shifts errors k q cover

theorem zero (A : Set Nat) (B : NtupleCondition A 3)
    (small : ∀p n : Nat,0<p → ∃L h : Nat,n≤L ∧ p*(4*h+1)^3<L ∧
      ∃shifts : List Int,∃errors : List Edge,
        shifts.length≤h ∧ errors.length≤h^2 ∧ UnfoldedGapDictionary.Explains A L shifts errors) :
    atTop.liminf (fun L : Nat => (A∩Icc 1 L).ncard/(L:ℝ)^(1/3:ℝ))=0 :=
  GapDictionaryZero.zero A B small

end Erdos41.GapDictionaryUpstream
#print axioms Erdos41.GapDictionaryUpstream.finite
#print axioms Erdos41.GapDictionaryUpstream.zero
