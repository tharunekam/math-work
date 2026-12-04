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
      refine (wellFounded_lt : WellFounded ((· < ·) : A i → A i → Prop)).induction (C := fun w : A i => Acc ((· < ·) : (Σₗ k : ℕ, A k) → (Σₗ k : ℕ, A k) → Prop) (toLex ⟨i,w⟩)) x ?_
      intro x hx
      constructor
      rintro ⟨j,y⟩ h
      change Sigma.Lex (· < ·) (fun k (v w : A k) => v<w) ⟨j,y⟩ ⟨i,x⟩ at h
      cases h with
      | left a b hlt => exact ih _ hlt _
      | right a b hlt => exact hx _ hlt
  exact ⟨⟨fun ⟨i,x⟩ => go i x⟩⟩

attribute [instance] sigmaWF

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
  exact Ordinal.type_eq_zero_of_empty _
theorem type_leaf : typeLT (Leaf Tree.leaf) = 1 := by
  exact Ordinal.type_eq_one_of_unique _

def sigmaType (f : ℕ → Tree) : Ordinal.{0} := by
  letI := sigmaWF (fun i => Leaf (f i))
  exact typeLT (Σₗ i : ℕ, Leaf (f i))

theorem type_node (f : ℕ → Tree) : typeLT (Leaf (.node f)) = sigmaType f := rfl
end W19PrefixTree
