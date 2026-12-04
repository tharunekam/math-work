import Init

namespace MemoryFallback

-- Same lprod and subl recursions as the attributed certificate checker.
def lprod : List Nat → Nat
  | [] => 1
  | a :: l => a * lprod l
def subl : List Nat → List (List Nat)
  | [] => [[]]
  | a :: l => subl l ++ (subl l).map (fun s => a :: s)

-- Enumerate exactly the same products without constructing a list of subsets.
def allProducts (f : Nat → Bool) : List Nat → Nat → Bool
  | [], t => f t
  | a :: xs, t => allProducts f xs t && allProducts f xs (t*a)

theorem allProducts_eq (f : Nat → Bool) (xs : List Nat) (t : Nat) :
    allProducts f xs t = (subl xs).all (fun s => f (t*lprod s)) := by
  induction xs generalizing t with
  | nil => simp [allProducts, subl, lprod]
  | cons a xs ih => simp [allProducts, subl, List.all_append, ih, Function.comp_def, lprod, Nat.mul_assoc]

theorem cand_projection (f : Nat → Bool) (xs : List Nat) :
    allProducts f xs 1 = (subl xs).all (fun s => f (lprod s)) := by
  simpa using allProducts_eq f xs 1

#print axioms cand_projection
end MemoryFallback
