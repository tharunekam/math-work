module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import UnfoldedMixedShellCharge
public import DigitExteriorPacking

@[expose] public section
namespace Erdos41.OriginalDigitExteriors
open DigitExteriorPacking

/-- In an ordinary B₃ set, two different equal-length grammar interiors can be
accepted in at most one exterior after the trailing digit length is fixed. -/
theorem one (A : Set Nat) (B : NtupleCondition A 3) (base inner suffix lo hi : Nat)
    (basePos : 0<base) (ord : lo<hi) (contexts : List Exterior) (clean : contexts.Nodup)
    (accepted : ∀ r∈contexts,r.2<base^suffix ∧
      insertWord (base^inner) (base^suffix) lo r∈A ∧
      insertWord (base^inner) (base^suffix) hi r∈A) : contexts.length≤1 :=
  B3_exteriors (UnfoldedMixedShellCharge.unique A B) (base^inner) (base^suffix) lo hi
    (Nat.pow_pos basePos) (Nat.pow_pos basePos) ord contexts clean accepted

end Erdos41.OriginalDigitExteriors
#print axioms Erdos41.OriginalDigitExteriors.one
