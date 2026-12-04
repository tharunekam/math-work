/- SPDX-License-Identifier: Apache-2.0
The abstract sigma leaf order really is the ordinary lexicographic order
on the complete finite paths, and distinct leaves have distinct paths.
-/
import W19PrefixTree
import Mathlib.Data.List.Lex
namespace W19PrefixPaths
open W19PrefixTree

theorem lex_iff (t : Tree) (x y : Leaf t) :
    x < y ↔ List.Lex (· < ·) (path t x) (path t y) := by
  induction t with
  | empty => exact nomatch x
  | leaf =>
    constructor
    · intro h; exact (lt_irrefl _ ((Subsingleton.elim y x) ▸ h)).elim
    · intro h; cases h
  | node f ih =>
    obtain ⟨i,x⟩ := x; obtain ⟨j,y⟩ := y
    change Sigma.Lex (· < ·) (fun k (a b : Leaf (f k)) => a<b) ⟨i,x⟩ ⟨j,y⟩ ↔
      List.Lex (· < ·) (i::path (f i) x) (j::path (f j) y)
    rw [List.cons_lex_cons_iff]
    constructor
    · rintro (⟨_,_,h⟩|⟨_,_,h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨rfl,(ih _ _ _).mp h⟩
    · rintro (h|⟨h,h'⟩)
      · exact .left _ _ h
      · cases h; exact .right _ _ ((ih _ _ _).mpr h')

theorem path_injective (t : Tree) : Function.Injective (path t) := by
  induction t with
  | empty => intro x; exact nomatch x
  | leaf => intro x y _; exact Subsingleton.elim _ _
  | node f ih =>
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have h' := List.cons.inj h
    cases h'.1
    exact congrArg (fun z => toLex (⟨i,z⟩ : Sigma _)) (ih _ h'.2)
end W19PrefixPaths
