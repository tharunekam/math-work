import W51ForcedWordTree

namespace W51.ForcedWordLedger
open W51.ForcedWordTree

structure Entry where
  period : Nat
  seed : Nat
  age : Nat
  word : Nat
  deriving DecidableEq

def Valid (r : Entry) : Prop :=
  Certified r.period r.seed r.age r.word ∧ r.age≤116 ∧ (r.seed=0 → r.age≤65)

instance (r : Entry) : Decidable (Valid r) := by
  unfold Valid
  infer_instance

def allChecked : List Entry → Bool
  | [] => true
  | r::rs => decide (Valid r) && allChecked rs

theorem valid_member (rs : List Entry) (all : allChecked rs=true) (r : Entry)
    (inside : r∈rs) : Valid r := by
  induction rs with
  | nil => cases inside
  | cons s ss ih =>
    obtain ⟨here,rest⟩ := Bool.and_eq_true_iff.mp all
    rcases List.mem_cons.mp inside with eq | later
    · subst r
      exact of_decide_eq_true here
    · exact ih rest later

theorem append_checks (as bs : List Entry) :
    allChecked (as++bs)=(allChecked as && allChecked bs) := by
  induction as with
  | nil => rfl
  | cons a more ih =>
    change (decide (Valid a) && allChecked (more++bs))=_
    rw [ih]
    exact (Bool.and_assoc _ _ _).symm

def contains : List Entry → Nat → Nat → Bool
  | [],_,_ => false
  | r::rs,n,p => (r.seed==n && r.period==p) || contains rs n p

theorem contains_member (as : List Entry) (n p : Nat) (found : contains as n p=true) :
    ∃ r, r∈as ∧ r.seed=n ∧ r.period=p := by
  induction as with
  | nil => cases found
  | cons a more ih =>
    rcases Bool.or_eq_true_iff.mp found with here | later
    · obtain ⟨seed,per⟩ := Bool.and_eq_true_iff.mp here
      exact ⟨a,by simp,beq_iff_eq.mp seed,beq_iff_eq.mp per⟩
    · obtain ⟨r,inside,seed,per⟩ := ih later
      exact ⟨r,List.mem_cons_of_mem _ inside,seed,per⟩

#print axioms valid_member
#print axioms append_checks
#print axioms contains_member
end W51.ForcedWordLedger
