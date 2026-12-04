import CatalogInput35
import CounterCap3SavedReview
import CornerSavedBlockerReview
import CornerBlockerNumericReview

/-!
Binding the saved counter and blocker proofs to the exact input table consumed
by the RUP checker. All row numbers here are zero-based. The two finite scans
compare complete signed clauses, including their order and multiplicity.
-/
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

open OMA.S_oeis_a214294 Std.Sat
open Packing35.PatternNormalizationReview
open Packing35.CatalogRupCore
namespace Packing35.CornerSuffixInputBindingReview

def inputRow (i : Nat) : CNF.Clause Nat :=
  CatalogRupReview.decodeClause (CatalogRupReview.inputClauses.get i)

def matches (saved : CNF Nat) (offset j : Nat) : Bool :=
  saved.clauses[j]? == some (inputRow (offset+j))

theorem row_from_formula (saved : CNF Nat) (offset j : Nat)
    (bound : matches saved offset j = true) (a : Nat → Bool)
    (sat : saved.eval a = true) :
    (inputRow (offset+j)).eval a = true := by
  have same : saved.clauses[j]? = some (inputRow (offset+j)) := by
    simpa only [matches,beq_iff_eq] using bound
  exact (Array.all_eq_true'.mp sat) _ (Array.mem_of_getElem? same)

theorem counter_binding_all :
    scan (matches CornerCounterReview.savedCounterFormula 53840) 0 2017 = true := by
  decide +kernel

theorem blocker_binding_all :
    scan (matches CornerSavedBlockerReview.savedBlockerFormula 55857) 0 662 = true := by
  decide +kernel

theorem counter_row_physical (F : Family)
    (three : (CornerBlockerReview.nwHoles F).card = 3)
    (j : Nat) (limit : j < 2017) :
    (inputRow (53840+j)).eval (CornerBlockerNumericReview.extendedPhysical F) = true := by
  apply row_from_formula CornerCounterReview.savedCounterFormula 53840 j
    (scan_at counter_binding_all (Nat.zero_le j) (by simpa using limit))
  have cap : (CornerBlockerNumericReview.encodedHoles F).card ≤ 3 :=
    le_of_eq ((CornerBlockerNumericReview.encoded_card F).trans three)
  exact CornerCounterReview.saved_counter_physical
    (CornerIncidenceReview.physical F) (CornerBlockerNumericReview.encodedHoles F)
    cap (CornerBlockerNumericReview.physical_holes F)

theorem blocker_formula_physical (F : Family)
    (three : (CornerBlockerReview.nwHoles F).card = 3)
    (missing : ∀ i : PatternIndex,CornerBlockerReview.nwHoles F ≠ pattern i) :
    CornerSavedBlockerReview.savedBlockerFormula.eval
      (CornerBlockerNumericReview.extendedPhysical F) = true := by
  apply CornerSavedBlockerReview.saved_blockers_physical
    (CornerBlockerNumericReview.extendedPhysical F) (CornerBlockerReview.nwHoles F)
    (CornerBlockerReview.nw_inside F) three missing
  intro p inside
  simpa only [CornerSavedBlockerReview.holeCode,CornerBlockerNumericReview.holeId,
    CornerBlockerNumericReview.rank,CornerBlockerReview.holeValue,Nat.add_assoc]
    using CornerBlockerNumericReview.extended_on_region F p inside

theorem blocker_row_physical (F : Family)
    (three : (CornerBlockerReview.nwHoles F).card = 3)
    (missing : ∀ i : PatternIndex,CornerBlockerReview.nwHoles F ≠ pattern i)
    (j : Nat) (limit : j < 662) :
    (inputRow (55857+j)).eval (CornerBlockerNumericReview.extendedPhysical F) = true := by
  exact row_from_formula CornerSavedBlockerReview.savedBlockerFormula 55857 j
    (scan_at blocker_binding_all (Nat.zero_le j) (by simpa using limit))
    (CornerBlockerNumericReview.extendedPhysical F)
    (blocker_formula_physical F three missing)

/-- The last 2,679 actual input rows hold in the same numeric model used by
    the incidence bridge. No satisfaction assumption about the RUP input is used. -/
theorem suffix_physical (F : Family)
    (three : (CornerBlockerReview.nwHoles F).card = 3)
    (missing : ∀ i : PatternIndex,CornerBlockerReview.nwHoles F ≠ pattern i)
    (i : Nat) (lower : 53840 ≤ i) (upper : i < 56519) :
    (inputRow i).eval (CornerBlockerNumericReview.extendedPhysical F) = true := by
  by_cases counter : i < 55857
  · have eq : 53840+(i-53840) = i := by omega
    simpa only [eq] using counter_row_physical F three (i-53840) (by omega)
  · have eq : 55857+(i-55857) = i := by omega
    simpa only [eq] using blocker_row_physical F three missing (i-55857) (by omega)

#print axioms row_from_formula
#print axioms counter_binding_all
#print axioms blocker_binding_all
#print axioms counter_row_physical
#print axioms blocker_formula_physical
#print axioms blocker_row_physical
#print axioms suffix_physical
end Packing35.CornerSuffixInputBindingReview
