module
prelude
public import Lookup
public import Init.Data.List.Perm
public import Init.Data.List.Pairwise
@[expose] public section
namespace WitegTinySort

def ins (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b::bs => if a ≤ b then a::b::bs else b::ins a bs

def sort : List Nat → List Nat
  | [] => []
  | a::t => ins a (sort t)

theorem ins_perm (a : Nat) (xs : List Nat) : (ins a xs).Perm (a::xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons b bs ih =>
    unfold ins
    split
    · exact List.Perm.refl _
    · exact (ih.cons b).trans (List.Perm.swap a b bs)

theorem sort_perm (xs : List Nat) : (sort xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons a xs ih => exact (ins_perm a (sort xs)).trans (ih.cons a)

theorem ins_ordered (a : Nat) (xs : List Nat) (h : xs.Pairwise (· ≤ ·)) :
    (ins a xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [ins]
  | cons b bs ih =>
    obtain ⟨front,tail⟩ := List.pairwise_cons.mp h
    unfold ins
    split
    · rename_i hab
      apply List.pairwise_cons.mpr ⟨?_, h⟩
      intro q hq
      obtain rfl | member := List.mem_cons.mp hq
      · exact hab
      · exact Nat.le_trans hab (front q member)
    · rename_i hba
      apply List.pairwise_cons.mpr ⟨?_, ih tail⟩
      intro q hq
      have mem := (ins_perm a bs).mem_iff.mp hq
      obtain rfl | member := List.mem_cons.mp mem
      · exact Nat.le_of_lt (Nat.lt_of_not_ge hba)
      · exact front q member

theorem sort_ordered (xs : List Nat) : (sort xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih => exact ins_ordered a (sort xs) ih

theorem mergeSort_eq (xs : List Nat) : xs.mergeSort = sort xs := by
  apply List.Perm.eq_of_pairwise (le := fun a b : Nat => a ≤ b)
  · intro a b _ _ ha hb
    exact Nat.le_antisymm ha hb
  · have h := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
        (fun _ _ _ h₁ h₂ => decide_eq_true (Nat.le_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂)))
        (fun a b => by rcases Nat.le_total a b with ab | ba <;> simp [*]) xs
    simpa using h
  · exact sort_ordered xs
  · exact (List.mergeSort_perm xs _).trans (sort_perm xs).symm
end WitegTinySort
