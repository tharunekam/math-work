prelude
import FiveHardGuard
import Init.Data.Nat.Lemmas
import Init.Data.List.Basic

/-! Two physical neighborhoods joined by an edge are disjoint. Their degree
sum is at most the number of vertices whose profiles lie in either envelope. -/
namespace W113.WitnessUnionDegree
open W113.FiveHardGuard

def tally {V : Type} (a : V → Bool) : List V → Nat
  | [] => 0
  | v :: rest => count (a v) + tally a rest

theorem one : ∀ (x y u v : Bool), (x = true → u = true) →
    (y = true → v = true) → (x = true → y = true → False) →
    count x + count y ≤ count (u || v)
  | false, false, false, false, leftOk, rightOk, sep => by decide
  | false, false, false, true, leftOk, rightOk, sep => by decide
  | false, false, true, false, leftOk, rightOk, sep => by decide
  | false, false, true, true, leftOk, rightOk, sep => by decide
  | false, true, false, false, leftOk, rightOk, sep => by cases (rightOk rfl)
  | false, true, false, true, leftOk, rightOk, sep => by decide
  | false, true, true, false, leftOk, rightOk, sep => by cases (rightOk rfl)
  | false, true, true, true, leftOk, rightOk, sep => by decide
  | true, false, false, false, leftOk, rightOk, sep => by cases (leftOk rfl)
  | true, false, false, true, leftOk, rightOk, sep => by cases (leftOk rfl)
  | true, false, true, false, leftOk, rightOk, sep => by decide
  | true, false, true, true, leftOk, rightOk, sep => by decide
  | true, true, false, false, leftOk, rightOk, sep => False.elim (sep rfl rfl)
  | true, true, false, true, leftOk, rightOk, sep => False.elim (sep rfl rfl)
  | true, true, true, false, leftOk, rightOk, sep => False.elim (sep rfl rfl)
  | true, true, true, true, leftOk, rightOk, sep => False.elim (sep rfl rfl)

theorem union_tally {V : Type} (x y u v : V → Bool)
    (leftOk : ∀ a, x a = true → u a = true)
    (rightOk : ∀ a, y a = true → v a = true)
    (sep : ∀ a, x a = true → y a = true → False) (xs : List V) :
    tally x xs + tally y xs ≤ tally (fun a => u a || v a) xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    change (count (x a) + tally x xs) + (count (y a) + tally y xs) ≤
      count (u a || v a) + tally (fun b => u b || v b) xs
    have row := one (x a) (y a) (u a) (v a) (leftOk a) (rightOk a) (sep a)
    calc
      (count (x a) + tally x xs) + (count (y a) + tally y xs) =
          (count (x a) + count (y a)) + (tally x xs + tally y xs) := by
        simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      _ ≤ _ := Nat.add_le_add row ih

theorem joined_degree {V : Type} (E : V → V → Bool) (x y : V)
    (joined : E x y = true)
    (triangleFree : ∀ a b c, E a b = true → E a c = true → E b c = true → False)
    (u v : V → Bool) (ux : ∀ a, E x a = true → u a = true)
    (vy : ∀ a, E y a = true → v a = true) (xs : List V) (d : Nat)
    (dx : d ≤ tally (E x) xs) (dy : d ≤ tally (E y) xs) :
    d + d ≤ tally (fun a => u a || v a) xs :=
  Nat.le_trans (Nat.add_le_add dx dy)
    (union_tally (E x) (E y) u v ux vy (fun a => triangleFree x y a joined) xs)

#print axioms W113.WitnessUnionDegree.union_tally
#print axioms W113.WitnessUnionDegree.joined_degree
end W113.WitnessUnionDegree
