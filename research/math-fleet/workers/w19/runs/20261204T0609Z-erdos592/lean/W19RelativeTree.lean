/-
SPDX-License-Identifier: Apache-2.0
Two kinds of proper subtree descent. Wide child numbers are actual
letters of the lower alphabet. Thin natural child indices are only
structural; they contribute no lower physical symbol.
-/
import W19PrefixTree
namespace W19RelativeTree
open Ordinal

inductive Tree (A : Type) : Type
  | empty
  | leaf
  | wide (children : A → Tree A)
  | thin (children : ℕ → Tree A)

abbrev Leaf {A : Type} : Tree A → Type
  | .empty => Empty
  | .leaf => PUnit
  | .wide f => Σₗ i : A, Leaf (f i)
  | .thin f => Σₗ i : ℕ, Leaf (f i)

instance leafOrder {A : Type} [LinearOrder A] : (t : Tree A) → LinearOrder (Leaf t)
  | .empty => inferInstanceAs (LinearOrder Empty)
  | .leaf => inferInstanceAs (LinearOrder PUnit)
  | .wide f =>
    letI (i : A) := leafOrder (f i)
    inferInstanceAs (LinearOrder (Σₗ i : A, Leaf (f i)))
  | .thin f =>
    letI (i : ℕ) := leafOrder (f i)
    inferInstanceAs (LinearOrder (Σₗ i : ℕ, Leaf (f i)))

theorem sigmaWF {I : Type} [LinearOrder I] [WellFoundedLT I]
    (Z : I → Type) [∀ i,LinearOrder (Z i)] [∀ i,WellFoundedLT (Z i)] : WellFoundedLT (Σₗ i : I,Z i) := by
  have go (i : I) : ∀ z : Z i, Acc (· < ·) (toLex (⟨i,z⟩ : Sigma Z)) := by
    refine (wellFounded_lt : WellFounded ((· < ·) : I → I → Prop)).induction
      (C := fun j : I => ∀ z : Z j, Acc ((· < ·) : (Σₗ k : I,Z k) → _ → Prop) (toLex ⟨j,z⟩)) i ?_
    intro i ih z
    refine (wellFounded_lt : WellFounded ((· < ·) : Z i → Z i → Prop)).induction
      (C := fun w : Z i => Acc ((· < ·) : (Σₗ k : I,Z k) → _ → Prop) (toLex ⟨i,w⟩)) z ?_
    intro z hz
    constructor
    rintro ⟨j,y⟩ h
    change Sigma.Lex (· < ·) (fun k (v w : Z k) => v<w) ⟨j,y⟩ ⟨i,z⟩ at h
    cases h with
    | left a b hlt => exact ih _ hlt _
    | right a b hlt => exact hz _ hlt
  exact ⟨⟨fun ⟨i,z⟩ => go i z⟩⟩

instance (priority := 950) sigmaWellFounded {I : Type} [LinearOrder I] [WellFoundedLT I]
    (Z : I → Type) [∀ i,LinearOrder (Z i)] [∀ i,WellFoundedLT (Z i)] : WellFoundedLT (Σₗ i : I,Z i) := sigmaWF Z

private theorem leafWF' {A : Type} [LinearOrder A] [WellFoundedLT A] :
    (t : Tree A) → WellFoundedLT (Leaf t)
  | .empty => inferInstanceAs (WellFoundedLT Empty)
  | .leaf => inferInstanceAs (WellFoundedLT PUnit)
  | .wide f =>
    letI (i : A) := leafWF' (f i)
    sigmaWF (fun i => Leaf (f i))
  | .thin f =>
    letI (i : ℕ) := leafWF' (f i)
    sigmaWF (fun i => Leaf (f i))

instance leafWF {A : Type} [LinearOrder A] [WellFoundedLT A] (t : Tree A) : WellFoundedLT (Leaf t) := leafWF' t

def symbols {A : Type} : (t : Tree A) → Leaf t → List A
  | .empty, x => nomatch x
  | .leaf, _ => []
  | .wide f, ⟨a,x⟩ => a :: symbols (f a) x
  | .thin f, ⟨i,x⟩ => symbols (f i) x

def ofWide {A : Type} {f : A → Tree A} (i : A) (x : Leaf (f i)) : Leaf (.wide f) := toLex ⟨i,x⟩
def ofThin {A : Type} {f : ℕ → Tree A} (i : ℕ) (x : Leaf (f i)) : Leaf (.thin f) := toLex ⟨i,x⟩

theorem symbols_wide {A : Type} {f : A → Tree A} (i : A) (x : Leaf (f i)) :
    symbols (.wide f) (ofWide i x) = i :: symbols (f i) x := rfl
theorem symbols_thin {A : Type} {f : ℕ → Tree A} (i : ℕ) (x : Leaf (f i)) :
    symbols (.thin f) (ofThin i x) = symbols (f i) x := rfl

def Fits {A : Type} : Tree A → Ordinal.{0} → Prop
  | .empty, _ => True
  | .leaf, _ => True
  | .wide f, r => ∀ i, ∃ s<r, Fits (f i) s
  | .thin f, r => ∀ i, ∃ s<r, Fits (f i) s

theorem Fits.empty {A : Type} {r : Ordinal.{0}} : Fits (Tree.empty : Tree A) r := trivial
theorem Fits.leaf {A : Type} {r : Ordinal.{0}} : Fits (Tree.leaf : Tree A) r := trivial
theorem Fits.wide {A : Type} {f : A → Tree A} {r : Ordinal.{0}}
    (h : ∀ i, ∃ s<r, Fits (f i) s) : Fits (.wide f) r := h
theorem Fits.thin {A : Type} {f : ℕ → Tree A} {r : Ordinal.{0}}
    (h : ∀ i, ∃ s<r, Fits (f i) s) : Fits (.thin f) r := h

theorem type_empty {A : Type} [LinearOrder A] [WellFoundedLT A] :
    typeLT (Leaf (Tree.empty : Tree A)) = 0 := Ordinal.type_eq_zero_iff_isEmpty.mpr inferInstance
theorem type_leaf {A : Type} [LinearOrder A] [WellFoundedLT A] :
    typeLT (Leaf (Tree.leaf : Tree A)) = 1 := Ordinal.type_eq_one_of_unique _

noncomputable def sigmaType {I : Type} [LinearOrder I] [WellFoundedLT I] (Z : I → Type)
    [∀ i,LinearOrder (Z i)] [∀ i,WellFoundedLT (Z i)] : Ordinal.{0} := by
  letI := sigmaWF Z
  exact typeLT (Σₗ i : I,Z i)

theorem typeWide {A : Type} [LinearOrder A] [WellFoundedLT A] (f : A → Tree A) :
    typeLT (Leaf (.wide f)) = sigmaType (fun i => Leaf (f i)) := rfl
theorem typeThin {A : Type} [LinearOrder A] [WellFoundedLT A] (f : ℕ → Tree A) :
    typeLT (Leaf (.thin f)) = sigmaType (fun i => Leaf (f i)) := rfl
end W19RelativeTree
