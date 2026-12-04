/- SPDX-License-Identifier: Apache-2.0
A well-founded natural-branching tree: every actual leaf gives a finite
natural path; the leaf order compares the child number first.
-/
import Mathlib.Data.Sigma.Order
import Mathlib.SetTheory.Ordinal.Arithmetic
namespace W19PrefixTree
open Ordinal
inductive Tree : Type
  | empty
  | leaf
  | node (children : ℕ → Tree)

abbrev Leaf : Tree → Type
  | .empty => Empty
  | .leaf => PUnit
  | .node f => Σₗ i : ℕ, Leaf (f i)

instance leafOrder : (t : Tree) → LinearOrder (Leaf t)
  | .empty => inferInstanceAs (LinearOrder Empty)
  | .leaf => inferInstanceAs (LinearOrder PUnit)
  | .node f =>
    letI (i : ℕ) := leafOrder (f i)
    inferInstanceAs (LinearOrder (Σₗ i : ℕ, Leaf (f i)))

theorem sigmaWF (A : ℕ → Type) [∀ i,LinearOrder (A i)] [∀ i,WellFoundedLT (A i)] :
    WellFoundedLT (Σₗ i : ℕ, A i) := by
  have go (i : ℕ) : ∀ x : A i, Acc (· < ·) (toLex (⟨i,x⟩ : Sigma A)) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro x
      induction x using (wellFounded_lt.induction) with
      | h x hx =>
        constructor
        rintro ⟨j,y⟩ h
        rcases Sigma.Lex.lt_def.mp h with h | ⟨e,h⟩
        · exact ih j h y
        · cases e; exact hx y h
  exact ⟨⟨fun ⟨i,x⟩ => go i x⟩⟩

private theorem leafWF' : (t : Tree) → WellFoundedLT (Leaf t)
  | .empty => inferInstanceAs (WellFoundedLT Empty)
  | .leaf => inferInstanceAs (WellFoundedLT PUnit)
  | .node f =>
    letI (i : ℕ) := leafWF' (f i)
    sigmaWF (fun i => Leaf (f i))

instance leafWF (t : Tree) : WellFoundedLT (Leaf t) := leafWF' t

def path : (t : Tree) → Leaf t → List ℕ
  | .empty, x => nomatch x
  | .leaf, _ => []
  | .node f, ⟨i,x⟩ => i :: path (f i) x

theorem type_empty : typeLT (Leaf Tree.empty) = 0 := by
  exact Ordinal.type_eq_zero_of_isEmpty _
theorem type_leaf : typeLT (Leaf Tree.leaf) = 1 := by
  exact Ordinal.type_eq_one_of_unique _

theorem type_node (f : ℕ → Tree) :
    typeLT (Leaf (.node f)) =
      @typeLT (Σₗ i : ℕ, Leaf (f i)) (inferInstanceAs (LinearOrder (Σₗ i : ℕ, Leaf (f i)))).toPartialOrder.toPreorder.toLT
        (sigmaWF (fun i => Leaf (f i))) := by rfl
end W19PrefixTree
