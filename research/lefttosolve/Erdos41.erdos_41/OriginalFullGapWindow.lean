module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import AllGapWindows

@[expose] public section
namespace Erdos41.OriginalGapIdentity

/-- Count the whole positive gap set at once and remove every site of A from its output palette. -/
theorem translated (A : Set Nat) (B : NtupleCondition A 3)
    (T : Finset Nat) (L h K H : Nat) (anchors : ∀ x ∈ T, x ∈ A ∧ L≤x ∧ x≤L+h) :
    (T.card-1)*(UnfoldedGapBanach.positiveGaps A ∩ Set.Icc K (K+H)).ncard ≤
      (if L+h≤K then 1 else 2) * (SharpGapPalette.available A (L+K) (L+K+h+H)).card :=
  AllGapWindows.translated A B T L h K H anchors

end Erdos41.OriginalGapIdentity
#print axioms Erdos41.OriginalGapIdentity.translated
