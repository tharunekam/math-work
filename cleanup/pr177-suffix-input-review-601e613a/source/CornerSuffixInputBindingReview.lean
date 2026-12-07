import CatalogInput35
import CounterCap3SavedReview
import CornerSavedBlockerReview
import CornerBlockerNumericReview

/-!
Binding the saved counter and blocker proofs to the exact input table consumed
by the RUP checker. All row numbers here are zero-based. The two finite list equalities
compare complete signed clauses, including their order and multiplicity.
The original scan interfaces are then derived symbolically from those equalities.
-/
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

open OMA.S_oeis_a214294 Std.Sat
open Packing35.PatternNormalizationReview
open Packing35.CatalogRupCore
namespace Packing35.CornerSuffixInputBindingReview

def inputRow (i : Nat) : CNF.Clause Nat :=
  CatalogRupReview.decodeClause (CatalogRupReview.inputClauses.get i)

def rowMatches (saved : CNF Nat) (offset j : Nat) : Bool :=
  saved.clauses[j]? == some (inputRow (offset+j))

theorem row_from_formula (saved : CNF Nat) (offset j : Nat)
    (bound : rowMatches saved offset j = true) (a : Nat → Bool)
    (sat : saved.eval a = true) :
    (inputRow (offset+j)).eval a = true := by
  have same : saved.clauses[j]? = some (inputRow (offset+j)) := by
    simpa only [rowMatches,beq_iff_eq] using bound
  exact (Array.all_eq_true'.mp sat) _ (Array.mem_of_getElem? same)

def inputSlice (offset count : Nat) : List (CNF.Clause Nat) :=
  (List.range count).map (fun j => inputRow (offset+j))

/-- One linear comparison of the complete saved counter list. -/
theorem counter_binding_list :
    CornerCounterReview.savedCounterClauses = inputSlice 53840 2017 := by
  decide +kernel

/-- One linear comparison of the complete saved blocker list. -/
theorem blocker_binding_list :
    CornerSavedBlockerReview.savedRows.toList = inputSlice 55857 662 := by
  decide +kernel

private theorem matches_of_list_eq (saved : CNF Nat) (offset count : Nat)
    (agree : saved.clauses.toList = inputSlice offset count)
    (j : Nat) (limit : j < count) : rowMatches saved offset j = true := by
  have indexed : saved.clauses.toList[j]? = some (inputRow (offset+j)) := by
    rw [agree]
    simp only [inputSlice,List.getElem?_map,List.getElem?_range limit,Option.map_some]
  have same : saved.clauses[j]? = some (inputRow (offset+j)) := by
    simpa only [Array.getElem?_toList] using indexed
  simpa only [rowMatches,beq_iff_eq] using same

private theorem scan_from_pointwise {p : Nat → Bool} {a n : Nat}
    (every : ∀ i, a ≤ i → i < a+n → p i = true) : scan p a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change (p a && scan p (a+1) n) = true
    apply Bool.and_eq_true_iff.mpr
    constructor
    · exact every a (Nat.le_refl a) (by omega)
    · apply ih
      intro i lower upper
      exact every i (by omega) (by omega)

theorem counter_binding_all :
    scan (rowMatches CornerCounterReview.savedCounterFormula 53840) 0 2017 = true := by
  apply scan_from_pointwise
  intro j lower upper
  apply matches_of_list_eq CornerCounterReview.savedCounterFormula 53840 2017 _ j
    (by omega)
  change CornerCounterReview.savedCounterClauses = inputSlice 53840 2017
  exact counter_binding_list

theorem blocker_binding_all :
    scan (rowMatches CornerSavedBlockerReview.savedBlockerFormula 55857) 0 662 = true := by
  apply scan_from_pointwise
  intro j lower upper
  apply matches_of_list_eq CornerSavedBlockerReview.savedBlockerFormula 55857 662 _ j
    (by omega)
  exact blocker_binding_list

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
#print axioms counter_binding_list
#print axioms blocker_binding_list
#print axioms counter_binding_all
#print axioms blocker_binding_all
#print axioms counter_row_physical
#print axioms blocker_formula_physical
#print axioms blocker_row_physical
#print axioms suffix_physical
end Packing35.CornerSuffixInputBindingReview
