import CornerClauseWitnessReview
import CatalogInput35

open OMA.S_oeis_a214294 Std.Sat
namespace Packing35.CornerDerivedPrefixReview

def inputRow (i : Nat) : CNF.Clause Nat :=
  CatalogRupReview.decodeClause (CatalogRupReview.inputClauses.get i)

def rowCheck (i : Nat) : Bool :=
  CornerClauseWitnessReview.clauseCheck (inputRow i)

theorem scan_physical {F : Family} (packing : IsPacking 35 F)
    (start count : Nat)
    (accepted : CatalogRupCore.scan rowCheck start count = true)
    (b : Nat → Bool)
    (same : ∀ v, v < 1442 → b v = CornerIncidenceReview.physical F v)
    (i : Nat) (lower : start ≤ i) (upper : i < start + count) :
    (inputRow i).eval b = true := by
  exact CornerClauseWitnessReview.clauseCheck_sound packing (inputRow i)
    (CatalogRupCore.scan_at accepted lower upper) b same

#print axioms scan_physical
end Packing35.CornerDerivedPrefixReview
