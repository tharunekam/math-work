module
prelude
public import UnfoldedMixedShellCharge
public import GapFlipBinomials

@[expose] public section
namespace Erdos41.UnfoldedGapIdentity

/-- Complete count of proper, cancelled and reversed incidences of arbitrary selected site gaps. -/
theorem identity (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A) (T G : Finset Nat)
    (z : Nat → Nat) (old : ∀ x ∈ T, x ∈ A)
    (edges : ∀ d ∈ G, 0<d ∧ z d∈A ∧ z d+d∈A) :
    T.card*G.card = (GapSumsetCorrection.outside (fun x => x∈A) T G).card +
      (∑ u ∈ G.image z, ((GapFlipBinomials.upperAt T G z u).card).choose 2) +
      (GapSumsetCorrection.cancelled T G z).card :=
  GapFlipBinomials.identity _ (UnfoldedMixedShellCharge.unique A B) T G z old edges

end Erdos41.UnfoldedGapIdentity
#print axioms Erdos41.UnfoldedGapIdentity.identity
