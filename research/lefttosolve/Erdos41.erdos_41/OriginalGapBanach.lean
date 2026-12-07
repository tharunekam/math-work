module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import UnfoldedGapUniform

@[expose] public section
namespace Erdos41.OriginalGapBanach

/-- A translated interval of genuine positive gaps can be tested against anchors at any position. -/
theorem packing (A : Set Nat) (B : NtupleCondition A 3)
    (T G : Finset Nat) (L h K H : Nat) (z : Nat → Nat)
    (anchors : ∀ x ∈ T, x ∈ A ∧ L ≤ x ∧ x ≤ L + h)
    (gaps : ∀ d ∈ G, 0 < d ∧ K ≤ d ∧ d ≤ K + H ∧ z d ∈ A ∧ z d + d ∈ A) :
    (T.card - 1) * G.card ≤ 2 * (h + H + 1) :=
  UnfoldedGapBanach.packing A B T G L h K H z anchors gaps

/-- Positive gaps between sites have upper Banach density zero, uniformly over all translations. -/
theorem zero (A : Set Nat) (B : NtupleCondition A 3) (inf : A.Infinite) :
    ∀ p : Nat, ∃ N₀ : Nat, ∀ H, N₀ ≤ H → ∀ K,
      p * (UnfoldedGapBanach.positiveGaps A ∩ Set.Icc K (K + H)).ncard ≤ H :=
  UnfoldedGapBanach.zero A B inf

/-- The real interval densities tend to zero uniformly over every translated start. -/
theorem density (A : Set Nat) (B : NtupleCondition A 3) (inf : A.Infinite) :
    TendstoUniformly (fun H K : Nat =>
      ((UnfoldedGapBanach.positiveGaps A ∩ Set.Icc K (K+H)).ncard : ℝ) / ((H+1:Nat):ℝ))
      (fun _ => (0:ℝ)) Filter.atTop :=
  UnfoldedGapUniform.density A B inf

end Erdos41.OriginalGapBanach
#print axioms Erdos41.OriginalGapBanach.packing
#print axioms Erdos41.OriginalGapBanach.zero
#print axioms Erdos41.OriginalGapBanach.density
