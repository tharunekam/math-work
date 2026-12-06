module
prelude
public import Init

@[expose] public section
namespace Erdos41.FiniteSortedSupport

def insert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y::ys => if y<x then x::y::ys else if x=y then y::ys else y::insert x ys

theorem mem_insert (x z : Nat) (xs : List Nat) : z∈insert x xs ↔ z=x ∨ z∈xs := by
  induction xs with
  | nil => simp [insert]
  | cons y ys ih =>
    by_cases h : y<x
    · simp [insert,h]
    · by_cases e : x=y
      · subst x
        simp [insert]
      · simp [insert,h,e,ih,or_comm,or_left_comm,or_assoc]

theorem insert_length (x : Nat) (xs : List Nat) : (insert x xs).length≤xs.length+1 := by
  induction xs with
  | nil => simp [insert]
  | cons y ys ih =>
    by_cases h : y<x
    · simp [insert,h]
    · by_cases e : x=y
      · simp [insert,h,e]
      · simp only [insert,h,if_false,e,List.length_cons]
        omega

theorem insert_strict (x : Nat) (xs : List Nat) (order : xs.Pairwise (· > ·)) :
    (insert x xs).Pairwise (· > ·) := by
  induction xs with
  | nil => simp [insert]
  | cons y ys ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp order
    by_cases h : y<x
    · rw [insert,if_pos h]
      apply List.pairwise_cons.mpr
      refine ⟨?_,List.pairwise_cons.mpr ⟨first,rest⟩⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact h
      · exact (first z hz).trans h
    · by_cases e : x=y
      · rw [insert,if_neg h,if_pos e]
        exact List.pairwise_cons.mpr ⟨first,rest⟩
      · rw [insert,if_neg h,if_neg e]
        apply List.pairwise_cons.mpr
        refine ⟨?_,ih rest⟩
        intro z hz
        rcases (mem_insert x z ys).mp hz with rfl|hz
        · omega
        · exact first z hz

def sorted : List Nat → List Nat
  | [] => []
  | x::xs => insert x (sorted xs)

theorem mem_sorted (x : Nat) (xs : List Nat) : x∈sorted xs ↔ x∈xs := by
  induction xs with
  | nil => simp [sorted]
  | cons y ys ih => simp only [sorted,mem_insert,ih,List.mem_cons]

theorem sorted_length (xs : List Nat) : (sorted xs).length≤xs.length := by
  induction xs with
  | nil => simp [sorted]
  | cons x xs ih =>
    have h := insert_length x (sorted xs)
    change (insert x (sorted xs)).length≤xs.length+1
    omega

theorem sorted_strict (xs : List Nat) : (sorted xs).Pairwise (· > ·) := by
  induction xs with
  | nil => simp [sorted]
  | cons x xs ih => exact insert_strict x _ ih

end Erdos41.FiniteSortedSupport
#print axioms Erdos41.FiniteSortedSupport.mem_sorted
#print axioms Erdos41.FiniteSortedSupport.sorted_strict
