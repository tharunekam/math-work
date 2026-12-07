module
prelude
public import SingleDeletionCover
public import SortedTripleMask

@[expose] public section
namespace Erdos41.UnitTwentyOneDeletion
open SingleDeletionCover
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
set_option exponentiation.threshold 65536

def first : List Nat := [0,3,8,26,43,107,161,267,568,601,1071,1464,1810,2646,3333,3767,4543,5415,6610,7722]
def second : List Nat := [0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826]
def firstExtra (a : Nat) : List Nat := if a=107 then [8979] else if a=7722 then [8843] else []
def secondExtra (a : Nat) : List Nat := if a=6582 then [9161] else if a=7826 then [9084] else []

def check (row : List Nat) (extra : Nat → List Nat) : Bool :=
  row.all (fun a => decide (Covered row (extra a) a 9262))

theorem first_table : check first firstExtra=true := by decide +kernel
theorem second_table : check second secondExtra=true := by decide +kernel

private theorem necessary (row : List Nat) (extra : Nat → List Nat) (h : check row extra=true)
    (a x : Nat) (member : a∈row) (fresh : x∉row) (small : x≤9261)
    (valid : PrefixTransplant.B3 (fun y => y∈x::keep row a)) : x∈extra a := by
  have each := List.all_eq_true.mp h a member
  exact only valid row (extra a) a 9262 x (fun y hy => List.mem_cons_of_mem x hy) fresh
    (by omega) List.mem_cons_self (of_decide_eq_true each)

private theorem move_last (x : Nat) (row : List Nat)
    (h : PrefixTransplant.B3 (fun y => y∈row++[x])) :
    PrefixTransplant.B3 (fun y => y∈x::row) := by
  simpa [List.mem_append,or_comm] using h

theorem first_iff (a x : Nat) (old : a∈first) (fresh : x∉first) (small : x≤9261) :
    PrefixTransplant.B3 (fun y => y∈x::keep first a) ↔
      (a=107 ∧ x=8979) ∨ (a=7722 ∧ x=8843) := by
  constructor
  · intro valid
    have h := necessary first firstExtra first_table a x old fresh small valid
    by_cases u : a=107
    · simp [firstExtra,u] at h
      exact Or.inl ⟨u,h⟩
    · by_cases v : a=7722
      · simp [firstExtra,u,v] at h
        exact Or.inr ⟨v,h⟩
      · simp [firstExtra,u,v] at h
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    all_goals exact move_last _ _ (SortedTripleMask.b3_of_pass _ (by decide +kernel))

theorem second_iff (a x : Nat) (old : a∈second) (fresh : x∉second) (small : x≤9261) :
    PrefixTransplant.B3 (fun y => y∈x::keep second a) ↔
      (a=6582 ∧ x=9161) ∨ (a=7826 ∧ x=9084) := by
  constructor
  · intro valid
    have h := necessary second secondExtra second_table a x old fresh small valid
    by_cases u : a=6582
    · simp [secondExtra,u] at h
      exact Or.inl ⟨u,h⟩
    · by_cases v : a=7826
      · simp [secondExtra,u,v] at h
        exact Or.inr ⟨v,h⟩
      · simp [secondExtra,u,v] at h
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    all_goals exact move_last _ _ (SortedTripleMask.b3_of_pass _ (by decide +kernel))

end Erdos41.UnitTwentyOneDeletion
#print axioms Erdos41.UnitTwentyOneDeletion.first_iff
#print axioms Erdos41.UnitTwentyOneDeletion.second_iff
