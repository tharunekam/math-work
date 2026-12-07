module
prelude
public import FewGapsForceZero
public import GapConcentrationZero
public import OctadicGapScalars

@[expose] public section
namespace Erdos41.OctadicGapPrice
open FullForwardGapCount GapConcentrationZero

/-- A lasting contraction below four along any octadic ray forces the original zero liminf. -/
theorem slow (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A) (r p q : Nat)
    (hr : 0<r) (hp : 0<p) (lt : p<4*q)
    (step : ∀n,q*cumulative A (r*8^(n+1))≤p*cumulative A (r*8^n)) :
    Filter.atTop.liminf (fun H : Nat => ((A ∩ Set.Icc 1 H).ncard : ℝ)/(H:ℝ)^(1/3:ℝ))=0 :=
  FewGapsForceZero.zero A B (OctadicGapScalars.slow _ r p q hr hp lt step)

/-- A lasting expansion above four along any octadic ray with at least one gap also forces zero. -/
theorem fast (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A) (r p q : Nat)
    (hr : 0<r) (hq : 0<q) (lt : 4*q<p) (start : 0<cumulative A r)
    (step : ∀n,p*cumulative A (r*8^n)≤q*cumulative A (r*8^(n+1))) :
    Filter.atTop.liminf (fun H : Nat => ((A ∩ Set.Icc 1 H).ncard : ℝ)/(H:ℝ)^(1/3:ℝ))=0 := by
  apply GapConcentrationZero.zero A B
  intro C n
  obtain ⟨H,late,big⟩ := OctadicGapScalars.fast _ r p q hr hq lt start step C n
  have eq : cumulative A H=gaps A 0 H := by
    unfold cumulative gaps
    congr 1
    ext d
    constructor
    · rintro ⟨gap,_,hi⟩
      exact ⟨gap,Nat.zero_le _,by simpa only [Nat.zero_add] using hi⟩
    · rintro ⟨gap,_,hi⟩
      exact ⟨gap,gap.1,by simpa only [Nat.zero_add] using hi⟩
  exact ⟨H,late,0,eq ▸ big⟩

end Erdos41.OctadicGapPrice
#print axioms Erdos41.OctadicGapPrice.slow
#print axioms Erdos41.OctadicGapPrice.fast
