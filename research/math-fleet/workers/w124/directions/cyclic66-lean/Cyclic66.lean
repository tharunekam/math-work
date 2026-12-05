import Std

/-!
A regular cyclic Steiner 2-(66,6,1) design would have the cosets of the
subgroup of order six as its unique short block orbit. The two remaining
block orbits would give a relative difference family. This file excludes
such a family directly from the multiset of its ordered differences.
-/

namespace MO460505.Cyclic66

def difference (x y : Fin 66) : Nat := (x.val + 66 - y.val) % 66

def oddResidue (n : Nat) : Bool := n % 2 == 1

def oddPoint (x : Fin 66) : Bool := oddResidue x.val

def tally {α : Type} (f : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if f x then 1 else 0) + tally f xs

def pairs : List (Fin 66) → List (Fin 66) → List Nat
  | [], _ => []
  | x :: xs, ys => ys.map (difference x) ++ pairs xs ys

def odds (xs : List (Fin 66)) : Nat := tally oddPoint xs

def evens (xs : List (Fin 66)) : Nat := tally (fun x => !oddPoint x) xs

def requiredDifferences : List Nat :=
  List.replicate 12 0 ++ (List.range 66).filter (fun n => n % 11 != 0)

theorem tally_append {α : Type} (f : α → Bool) (xs ys : List α) :
    tally f (xs ++ ys) = tally f xs + tally f ys := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih => simp [tally, ih, Nat.add_assoc]

theorem tally_perm {α : Type} (f : α → Bool) {xs ys : List α}
    (h : xs.Perm ys) : tally f xs = tally f ys := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [tally, ih]
  | swap x y xs => simp [tally, Nat.add_left_comm]
  | trans h k ih jh => exact ih.trans jh

set_option maxRecDepth 10000 in
theorem difference_parity : ∀ x y : Fin 66,
    oddResidue (difference x y) = (oddPoint x != oddPoint y) := by
  decide

theorem row_count (x : Fin 66) (ys : List (Fin 66)) :
    tally oddResidue (ys.map (difference x)) =
      if oddPoint x then evens ys else odds ys := by
  induction ys with
  | nil => cases hx : oddPoint x <;> rfl
  | cons y ys ih =>
    cases hx : oddPoint x <;> cases hy : oddPoint y <;>
      simp [tally, odds, evens, difference_parity, hx, hy] at ih ⊢ <;> omega

theorem pair_count (xs ys : List (Fin 66)) :
    tally oddResidue (pairs xs ys) =
      odds xs * evens ys + evens xs * odds ys := by
  induction xs with
  | nil => simp [pairs, odds, evens, tally]
  | cons x xs ih =>
    rw [pairs, tally_append, row_count, ih]
    cases hx : oddPoint x <;>
      simp [odds, evens, tally, hx, Nat.add_mul, Nat.add_assoc, Nat.add_left_comm]

theorem partition_count (xs : List (Fin 66)) : odds xs + evens xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : oddPoint x <;> simp [odds, evens, tally, hx] at ih ⊢ <;> omega

theorem required_count : tally oddResidue requiredDifferences = 30 := by decide

set_option maxRecDepth 10000 in
private theorem impossible : ∀ a b c d : Fin 7,
    a.val + b.val = 6 → c.val + d.val = 6 →
    a.val * b.val + b.val * a.val + (c.val * d.val + d.val * c.val) ≠ 30 := by
  decide

/-- No two six-subsets form a relative difference family in Z/66 with
forbidden subgroup {0,11,22,33,44,55}. The twelve diagonal differences are
included as zeros on both sides, permitting a direct ordered-pair count. -/
theorem no_relative_difference_family (a b : List (Fin 66))
    (ha : a.length = 6) (hb : b.length = 6) :
    ¬ (pairs a a ++ pairs b b).Perm requiredDifferences := by
  intro coverage
  have pa := partition_count a
  have pb := partition_count b
  rw [ha] at pa
  rw [hb] at pb
  have total := tally_perm oddResidue coverage
  rw [tally_append, pair_count, pair_count, required_count] at total
  exact impossible ⟨odds a, by omega⟩ ⟨evens a, by omega⟩
    ⟨odds b, by omega⟩ ⟨evens b, by omega⟩ pa pb total

#print axioms no_relative_difference_family

end MO460505.Cyclic66
