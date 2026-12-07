module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import SchurScaleBudget

@[expose] public section
namespace Erdos41.OriginalSchurScaleBudget
open scoped BigOperators

/-- Weighted excess of densely occupied integer cells over one half obeys
a common budget across all nonoverlapping upper-half index ranges. -/
theorem multiscale (A : Set Nat) (B : NtupleCondition A 3)
    (T : Nat) (K : Finset Nat) (S : Nat → Finset Nat) (e w : Nat → Nat)
    (separate : ∀ r∈K,∀ s∈K,r<s → 2*r≤s)
    (inside : ∀ r∈K,∀ x∈S r,1≤x ∧ x≤2*r)
    (size : ∀ r∈K,(S r).card=r+e r)
    (heavy : ∀ r∈K,∀ x∈S r,w r≤(SchurCellPacking.cell A T x).card) :
    (∑ r ∈ K,(3*(e r)^2-e r)*(w r)^3)≤4*(3*T-2) :=
  SchurScaleBudget.multiscale A B T K S e w separate inside size heavy

/-- Every width and every lacunary family of superlevel counts of an ordinary
B₃ parent satisfies this fixed integer budget. -/
theorem actual (A : Set Nat) (B : NtupleCondition A 3)
    (T : Nat) (K : Finset Nat) (w : Nat → Nat)
    (separate : ∀ r∈K,∀ s∈K,r<s → 2*r≤s) :
    (∑ r ∈ K,(3*(SchurScaleBudget.excess A T r (w r))^2-
      SchurScaleBudget.excess A T r (w r))*(w r)^3)≤4*(3*T-2) :=
  SchurScaleBudget.actual A B T K w separate

end Erdos41.OriginalSchurScaleBudget
#print axioms Erdos41.OriginalSchurScaleBudget.multiscale
#print axioms Erdos41.OriginalSchurScaleBudget.actual
