module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import DenseWindowMultiplicity

@[expose] public section
namespace Erdos41.OriginalDenseWindowMultiplicity

/-- A genuinely B₃ set can have only this many disjoint dense windows of
the same width, independently of their positions and the size of the parent. -/
theorem blocks (A : Set Nat) (B : NtupleCondition A 3)
    {ι : Type*} (C : Finset ι) (q : ι → Finset Nat) (l : ι → Nat) (h m : Nat)
    (sites : ∀ i∈C,∀ x∈q i,x∈A ∧ l i≤x ∧ x≤l i+h)
    (separate : ∀ i∈C,∀ j∈C,∀ x∈q i,x∈q j → i=j)
    (rich : ∀ i∈C,m≤(q i).card) :
    (m-1)*(C.card*m.choose 2)≤2*(h+h+1) :=
  DenseWindowMultiplicity.blocks A B C q l h m sites separate rich

end Erdos41.OriginalDenseWindowMultiplicity
#print axioms Erdos41.OriginalDenseWindowMultiplicity.blocks
