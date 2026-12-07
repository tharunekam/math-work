prelude
import Init.Omega
import Init.Data.List.Lemmas

/-!
The four constructors are the inference rules used by the negative-state DAG.
A mask represents a partial set of extra residues. A completed support is
interpreted by a Boolean predicate on masks. This module is generic in both
the mask type and the test for an allowable mask size.
-/

namespace CyclicHall.RowDAG

def score {Mask : Type} (fits : Mask → Bool) : List (List Mask) → Nat
  | [] => 0
  | row :: rest => (if row.any fits then 1 else 0) + score fits rest

private theorem score_le_length {Mask : Type} (fits : Mask → Bool)
    (rows : List (List Mask)) : score fits rows ≤ rows.length := by
  induction rows with
  | nil => simp [score]
  | cons row rest ih =>
    cases h : row.any fits <;> simp [score, h] <;> omega

inductive Rejection {Mask : Type} (join : Mask → Mask → Mask) (possible : Mask → Prop) :
    List (List Mask) → Nat → Mask → Prop where
  | count {rows n x} (short : rows.length < n) : Rejection join possible rows n x
  | budget {rows n x} (over : ¬ possible x) : Rejection join possible rows n x
  | free {row rest n x} (next : Rejection join possible rest n x) :
      Rejection join possible (row :: rest) (n + 1) x
  | branch {row rest n x} (skip : Rejection join possible rest (n + 1) x)
      (take : ∀ t ∈ row, Rejection join possible rest n (join x t)) :
      Rejection join possible (row :: rest) (n + 1) x

theorem sound {Mask : Type} {join : Mask → Mask → Mask} {possible : Mask → Prop}
    (fits : Mask → Bool)
    (size_ok : ∀ x, fits x = true → possible x)
    (join_ok : ∀ x t, fits x = true → fits t = true → fits (join x t) = true)
    {rows : List (List Mask)} {n : Nat} {x : Mask} (proof : Rejection join possible rows n x) :
    fits x = true → score fits rows < n := by
  induction proof with
  | count short =>
    intro _
    exact Nat.lt_of_le_of_lt (score_le_length fits _) short
  | budget over =>
    intro hx
    exact False.elim (over (size_ok _ hx))
  | @free row rest need extra _ ih =>
    intro hx
    have hs := ih hx
    cases h : row.any fits <;> simp [score, h] <;> omega
  | @branch row rest need extra _ _ ihSkip ihTake =>
    intro hx
    cases h : row.any fits with
    | false => simpa [score, h] using ihSkip hx
    | true =>
      obtain ⟨t, ht, hfit⟩ := List.any_eq_true.mp h
      have hs := ihTake t ht (join_ok extra t hx hfit)
      simp [score, h]
      omega

#print axioms CyclicHall.RowDAG.sound

end CyclicHall.RowDAG
