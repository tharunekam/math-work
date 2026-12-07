module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import UnmarkedPairPeak

@[expose] public section
namespace Erdos41.OriginalUnmarkedPairPeak
open Set Filter CensoredPairRecords UnmarkedPairPeak

/-- Recover the original counting quantity at every cutoff from the unmarked set of pair sums. -/
theorem count (A : Set Nat) (B : NtupleCondition A 3) {a b : Nat}
    (ab : FirstTwo (fun x => x∈A) a b) (X : Nat) :
    peak (observed A (X+b)) (X+b) - zeroAdjustment A=(A∩Icc 1 X).ncard :=
  positive_count A (UnfoldedMixedShellCharge.unique A B) ab X

/-- The original real lower density equals the lower density obtained from the peak alone. -/
theorem liminf (A : Set Nat) (B : NtupleCondition A 3) {a b : Nat}
    (ab : FirstTwo (fun x => x∈A) a b) :
    atTop.liminf (fun X : Nat => (A∩Icc 1 X).ncard/(X:ℝ)^(1/3:ℝ)) =
    atTop.liminf (fun X : Nat =>
      ((peak (observed A (X+b)) (X+b)-zeroAdjustment A : Nat):ℝ)/(X:ℝ)^(1/3:ℝ)) := by
  apply congrArg (fun f : Nat→ℝ => Filter.atTop.liminf f)
  funext X
  rw [count A B ab X]

end Erdos41.OriginalUnmarkedPairPeak
#print axioms Erdos41.OriginalUnmarkedPairPeak.count
#print axioms Erdos41.OriginalUnmarkedPairPeak.liminf
