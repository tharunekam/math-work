module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import UnfoldedGapIdentity
public import SharpGapPalette

@[expose] public section
namespace Erdos41.OriginalGapIdentity

/-- The binomial loss at every lower site and the exact cancellations account for all incidences. -/
theorem identity (A : Set Nat) (B : NtupleCondition A 3) (T G : Finset Nat)
    (z : Nat → Nat) (old : ∀ x ∈ T, x ∈ A)
    (edges : ∀ d ∈ G, 0<d ∧ z d∈A ∧ z d+d∈A) :
    T.card*G.card = (GapSumsetCorrection.outside (fun x => x∈A) T G).card +
      (∑ u ∈ G.image z, ((GapFlipBinomials.upperAt T G z u).card).choose 2) +
      (GapSumsetCorrection.cancelled T G z).card :=
  UnfoldedGapIdentity.identity A B T G z old edges

/-- The only available outputs are holes of A, and separated windows use each hole at most once. -/
theorem holes (A : Set Nat) (B : NtupleCondition A 3)
    (T G : Finset Nat) (L h K H : Nat) (z : Nat → Nat)
    (anchors : ∀ x ∈ T, x ∈ A ∧ L ≤ x ∧ x ≤ L+h)
    (gaps : ∀ d ∈ G, 0<d ∧ K≤d ∧ d≤K+H ∧ z d∈A ∧ z d+d∈A) :
    (T.card-1)*G.card ≤ (if L+h≤K then 1 else 2) *
      (SharpGapPalette.available A (L+K) (L+K+h+H)).card :=
  SharpGapPalette.holes A B T G L h K H z anchors gaps

end Erdos41.OriginalGapIdentity
#print axioms Erdos41.OriginalGapIdentity.identity
#print axioms Erdos41.OriginalGapIdentity.holes
