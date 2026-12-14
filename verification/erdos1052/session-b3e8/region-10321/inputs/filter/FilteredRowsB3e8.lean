import PureNumericDefault

/-!
# Finite filtered-row closure for exact regional H3 assembly

Session sess-20261214-0606-b3e8. The original search and numeric certificate
mathematics retain the authorship recorded in PureNumericDefault. This helper
only transports explicitly supplied row closures through exact list membership.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
namespace E1052SessionB3e8.FilteredRows
open WitegForest

def AllClosed (mode : Mode) : List Nat → Prop
  | [] => True
  | w :: rows => (searchMode w 53 mode).unresolved = 0 ∧ AllClosed mode rows

theorem allClosed_each (mode : Mode) (rows : List Nat) :
    AllClosed mode rows → ∀ w, w ∈ rows →
      (searchMode w 53 mode).unresolved = 0 := by
  induction rows with
  | nil =>
    intro _ w hm
    cases hm
  | cons a rows ih =>
    intro h w hm
    rcases List.mem_cons.mp hm with heq | hmem
    · subst w
      exact h.1
    · exact ih h.2 w hmem

theorem closed_in_of_filter (region : Nat → Prop) [DecidablePred region]
    (mode : Mode) (rows : List Nat)
    (h : AllClosed mode (rows.filter fun w => decide (region w))) :
    ∀ w, region w → w ∈ rows → (searchMode w 53 mode).unresolved = 0 := by
  intro w hw hm
  apply allClosed_each mode _ h w
  apply List.mem_filter.mpr
  exact ⟨hm, by simpa only [decide_eq_true_eq] using hw⟩

theorem ordinary_filter_10321 :
    WitegRejectedCover.ordinaryRows.filter (fun w => decide (w = 10321)) = [] := by
  decide +kernel

theorem holes_filter_10321 :
    WitegRejectedCover.sixHoleRows.filter (fun w => decide (w = 10321)) = [10321] := by
  decide +kernel

theorem ordinary_at_10321 :
    ∀ w, w = 10321 → w ∈ WitegRejectedCover.ordinaryRows →
      (searchMode w 53 .ordinary).unresolved = 0 := by
  apply closed_in_of_filter (fun w => w = 10321) .ordinary
  rw [ordinary_filter_10321]
  exact True.intro

theorem holes_at_10321
    (closed : (searchMode 10321 53 .sixHoles).unresolved = 0) :
    ∀ w, w = 10321 → w ∈ WitegRejectedCover.sixHoleRows →
      (searchMode w 53 .sixHoles).unresolved = 0 := by
  apply closed_in_of_filter (fun w => w = 10321) .sixHoles
  rw [holes_filter_10321]
  exact ⟨closed, True.intro⟩

#print axioms allClosed_each
#print axioms closed_in_of_filter
#print axioms ordinary_filter_10321
#print axioms holes_filter_10321
#print axioms ordinary_at_10321
#print axioms holes_at_10321
end E1052SessionB3e8.FilteredRows
