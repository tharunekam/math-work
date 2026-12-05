prelude
import Init.Data.Bool
import Init.Data.List.Basic
import Init.Data.Nat.Lemmas

/-! A literal enumeration check for finite signed-block orientation constraints.
A present Boolean prescribes the orientation of that block for a fixed target
colour. A missing Boolean represents a block with no triple in the restriction. -/
namespace W163.FiniteCounts

def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => ((words n).map (false :: ·)) ++ ((words n).map (true :: ·))

def agreesWith : List (Option Bool) → List Bool → Bool
  | [], [] => true
  | none :: ps, _ :: bs => agreesWith ps bs
  | some p :: ps, b :: bs => (p == b) && agreesWith ps bs
  | _, _ => false

def freeCount : List (Option Bool) → Nat
  | [] => 0
  | none :: ps => freeCount ps + 1
  | some _ :: ps => freeCount ps

def total {A : Type _} (f : A → Nat) : List A → Nat
  | [] => 0
  | a :: xs => f a + total f xs

def indicator (b : Bool) : Nat := if b then 1 else 0

private theorem total_app {A : Type _} (f : A → Nat) (xs ys : List A) :
    total f (xs ++ ys) = total f xs + total f ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs h => simp [total, h, Nat.add_assoc]

private theorem total_map {A B : Type _} (f : B → Nat) (g : A → B) (xs : List A) :
    total f (xs.map g) = total (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs h => simp [total, h]

private theorem zero_total {A : Type _} (xs : List A) :
    total (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs h => simp [total, h]

/-- Count actual enumerated orientations matching the prescribed bits. -/
theorem matching_word_count (ps : List (Option Bool)) :
    total (fun w => indicator (agreesWith ps w)) (words ps.length) = 2 ^ freeCount ps := by
  induction ps with
  | nil => rfl
  | cons p ps h =>
    cases p with
    | none =>
      simp only [List.length_cons, words, total_app, total_map, agreesWith, freeCount]
      rw [h, Nat.pow_succ, Nat.mul_two]
    | some v =>
      cases v <;>
        simp [words, total_app, total_map, agreesWith, freeCount, indicator, zero_total] at * <;> exact h

private theorem total_plus {A : Type _} (f g : A → Nat) (xs : List A) :
    total (fun a => f a + g a) xs = total f xs + total g xs := by
  induction xs with
  | nil => rfl
  | cons x xs h => simp only [total, h]; exact Nat.add_add_add_comm ..    

/-- Double counting for a finite list of orientations and a finite list of
restrictions, by literal traversal of the incidence matrix. -/
theorem row_column_count {O I : Type _} (bad : O → I → Bool) (os : List O) (tests : List I) :
    total (fun o => total (fun i => indicator (bad o i)) tests) os =
    total (fun i => total (fun o => indicator (bad o i)) os) tests := by
  induction os with
  | nil => exact (zero_total tests).symm
  | cons o os ih =>
    simp only [total, ih]
    exact (total_plus _ _ _).symm

#print axioms matching_word_count
#print axioms row_column_count
end W163.FiniteCounts
