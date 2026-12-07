import Init.Data.List.Sort.Lemmas
import Lean.Elab.Tactic.Omega

namespace Erdos142Interval90.SpectrumListChecks

/-- Adjacent comparisons suffice to certify a strictly increasing list. -/
def rises (lower : Nat) : List Nat → Bool
  | [] => true
  | value :: tail => decide (lower < value) && rises value tail

theorem lower_than_members {lower : Nat} {values : List Nat}
    (checked : rises lower values = true) :
    ∀ value ∈ values, lower < value := by
  induction values generalizing lower with
  | nil => simp
  | cons head tail ih =>
    have both := Bool.and_eq_true_iff.mp checked
    have first : lower < head := of_decide_eq_true both.1
    intro value member
    rcases List.mem_cons.mp member with equal | later
    · simpa only [equal] using first
    · exact Nat.lt_trans first (ih both.2 value later)

theorem rises_nodup {lower : Nat} {values : List Nat}
    (checked : rises lower values = true) : values.Nodup := by
  induction values generalizing lower with
  | nil => exact List.nodup_nil
  | cons head tail ih =>
    have both := Bool.and_eq_true_iff.mp checked
    apply List.nodup_cons.mpr
    refine ⟨?_, ih both.2⟩
    intro member
    exact (Nat.lt_irrefl head) (lower_than_members both.2 head member)

theorem sorted_nodup {values : List Nat}
    (checked : rises 0 (values.mergeSort (fun a b => a ≤ b)) = true) : values.Nodup :=
  (List.mergeSort_perm values _).nodup (rises_nodup checked)

#print axioms lower_than_members
#print axioms rises_nodup
#print axioms sorted_nodup
end Erdos142Interval90.SpectrumListChecks
