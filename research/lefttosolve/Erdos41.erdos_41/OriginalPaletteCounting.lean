module
prelude
public import UnfoldedPaletteCounting
public import FormalConjectures.ErdosProblems.«41»

@[expose] public section
namespace Erdos41.OriginalPaletteCounting
open Set Filter
open scoped Topology

theorem individual (A : Set Nat) (B : NtupleCondition A 3)
    (sieve : SoftPaletteZero.ExcludesCritical (fun x => x ∈ A)) :
    Tendsto (fun N : Nat => (A ∩ Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ)) atTop (𝓝 0) :=
  UnfoldedPaletteCounting.individual A B sieve

theorem global_palette (A : Set Nat) (B : NtupleCondition A 3)
    (sieve : PaletteZeroDensity.UnboundedLoss (fun x => x ∈ A)) :
    Tendsto (fun N : Nat => (A ∩ Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ)) atTop (𝓝 0) :=
  UnfoldedPaletteCounting.global_palette A B sieve

theorem individual_zero (A : Set Nat) (B : NtupleCondition A 3)
    (sieve : SoftPaletteZero.ExcludesCritical (fun x => x ∈ A)) :
    atTop.liminf (fun N : Nat => (A ∩ Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ)) = 0 :=
  UnfoldedPaletteCounting.individual_zero A B sieve

theorem global_zero (A : Set Nat) (B : NtupleCondition A 3)
    (sieve : PaletteZeroDensity.UnboundedLoss (fun x => x ∈ A)) :
    atTop.liminf (fun N : Nat => (A ∩ Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ)) = 0 :=
  UnfoldedPaletteCounting.global_zero A B sieve

end Erdos41.OriginalPaletteCounting
#print axioms Erdos41.OriginalPaletteCounting.individual
#print axioms Erdos41.OriginalPaletteCounting.global_palette
#print axioms Erdos41.OriginalPaletteCounting.individual_zero
#print axioms Erdos41.OriginalPaletteCounting.global_zero
