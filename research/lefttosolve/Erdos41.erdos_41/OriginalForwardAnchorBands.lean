module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import ForwardAnchorBands

@[expose] public section
namespace Erdos41.OriginalForwardAnchorBands
open ForwardAnchorBands

theorem upper (A : Set Nat) (B : NtupleCondition A 3) (t : Nat) (pos : 0<t) :
    (sites A (t^3)).card≤5*t := ForwardAnchorBands.upper A B t pos

theorem enough (A : Set Nat) (B : NtupleCondition A 3) (p t : Nat) (pos : 0<t)
    (lower : ((8*(p+1))*t)^3 ≤ p*(A∩Set.Icc 1 (((8*(p+1))*t)^3)).ncard^3) :
    t≤(band A t ((8*(p+1))*t)).card := ForwardAnchorBands.enough A B p t pos lower

end Erdos41.OriginalForwardAnchorBands
#print axioms Erdos41.OriginalForwardAnchorBands.upper
#print axioms Erdos41.OriginalForwardAnchorBands.enough
