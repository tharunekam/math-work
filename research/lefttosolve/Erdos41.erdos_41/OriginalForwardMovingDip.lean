module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import ForwardMovingDip

@[expose] public section
namespace Erdos41.OriginalForwardMovingDip
open FullForwardGapCount ForwardAnchorBands ForwardRayScalars

theorem dip (A : Set Nat) (B : NtupleCondition A 3) (p n : Nat)
    (floor : ∀ H : Nat, n ≤ H → H ≤ p * (A ∩ Set.Icc 1 H).ncard ^ 3) (M s : Nat)
    (large : n≤s^3) (sp : 0<s) :
    ∃ a : Nat, a ∈ A ∧ s ^ 3 < a ∧ a ≤ ((8 * (p + 1)) ^ (2 * ((8 * (p + 1)) * M) + 1) * s) ^ 3 ∧
      M ^ 3 * a * (cumulative A (a + s ^ 3) - cumulative A a) ^ 3 < (s ^ 3) ^ 3 :=
  Erdos41.ForwardMovingDip.dip A B p n floor M s large sp

end Erdos41.OriginalForwardMovingDip
#print axioms Erdos41.OriginalForwardMovingDip.dip
