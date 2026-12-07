module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import OctadicGapPrice

@[expose] public section
namespace Erdos41.OriginalOctadicGapPrice
open FullForwardGapCount GapConcentrationZero

theorem slow (A : Set Nat) (B : NtupleCondition A 3) (r p q : Nat)
    (hr : 0<r) (hp : 0<p) (lt : p<4*q)
    (step : ∀n,q*cumulative A (r*8^(n+1))≤p*cumulative A (r*8^n)) :
    Filter.atTop.liminf (fun H : Nat => ((A ∩ Set.Icc 1 H).ncard : ℝ)/(H:ℝ)^(1/3:ℝ))=0 :=
  OctadicGapPrice.slow A B r p q hr hp lt step

theorem fast (A : Set Nat) (B : NtupleCondition A 3) (r p q : Nat)
    (hr : 0<r) (hq : 0<q) (lt : 4*q<p) (start : 0<cumulative A r)
    (step : ∀n,p*cumulative A (r*8^n)≤q*cumulative A (r*8^(n+1))) :
    Filter.atTop.liminf (fun H : Nat => ((A ∩ Set.Icc 1 H).ncard : ℝ)/(H:ℝ)^(1/3:ℝ))=0 :=
  OctadicGapPrice.fast A B r p q hr hq lt start step

end Erdos41.OriginalOctadicGapPrice
#print axioms Erdos41.OriginalOctadicGapPrice.slow
#print axioms Erdos41.OriginalOctadicGapPrice.fast
