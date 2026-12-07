module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import UnfoldedCubicDeadline
public import SecondEllipticCubicPrice

@[expose] public section
namespace Erdos41.OriginalEllipticLabels

/-- Every injective labelling by members of a B₃ set exceeds the cubic
coefficient 1544247915653983 / 10^15 at unbounded labels. -/
theorem cofinal (A : Set Nat) (B : NtupleCondition A 3) (f : Nat → Nat)
    (injective : ∀ i j, f i = f j → i = j) (sites : ∀ i, f i ∈ A) (n : Nat) :
    ∃ j, n < j ∧ SecondAngularData.p * (j + 1)^3 < SecondAngularData.q * f j :=
  SecondEllipticCubicPrice.cofinal f injective
    (UnfoldedCubicDeadline.indexed_unique A B f sites) n

end Erdos41.OriginalEllipticLabels
#print axioms Erdos41.OriginalEllipticLabels.cofinal
