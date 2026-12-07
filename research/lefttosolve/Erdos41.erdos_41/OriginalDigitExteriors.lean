module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import UnfoldedMixedShellCharge
public import CanonicalDigitContexts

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

/-- The same conclusion for lists of genuine most-significant-first digit strings. -/
theorem strings (A : Set Nat) (B : NtupleCondition A 3) (base suffix : Nat) (hb : 0<base)
    (lo hi : List Nat) (width : lo.length=hi.length)
    (ord : CanonicalDigitContexts.value base lo<CanonicalDigitContexts.value base hi)
    (rows : List CanonicalDigitContexts.Context) (clean : rows.Nodup)
    (ok : ∀ r∈rows,CanonicalDigitContexts.CanonicalPrefix r.1 ∧
      CanonicalDigitContexts.Digits base r.1 ∧ CanonicalDigitContexts.Digits base r.2 ∧
      r.2.length=suffix ∧ CanonicalDigitContexts.value base ((r.1++lo)++r.2)∈A ∧
      CanonicalDigitContexts.value base ((r.1++hi)++r.2)∈A) : rows.length≤1 :=
  CanonicalDigitContexts.count (gap_one (UnfoldedMixedShellCharge.unique A B))
    base suffix hb lo hi width ord rows clean ok

end Erdos41.OriginalDigitExteriors
#print axioms Erdos41.OriginalDigitExteriors.one
#print axioms Erdos41.OriginalDigitExteriors.strings
